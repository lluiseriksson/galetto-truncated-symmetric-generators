#!/usr/bin/env python3
"""Exact zero-float verification suite for the resolution of Galetto's Conjecture
(J. Pure Appl. Algebra 221 (2017), no. 2, 276-285; arXiv:1011.6068v5).

Strictly uses exact integers, fractions.Fraction, math.comb, math.factorial,
and math.gcd. Includes a self-AST audit guaranteeing zero float operations,
zero complex operations, and zero prohibited dynamic calls.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import pathlib
import sys
from collections import Counter
from fractions import Fraction


def ast_audit(path: pathlib.Path) -> tuple[int, int, int, int, int]:
    """Return (float_calls, float_consts, complex_items, banned_imports, dyn_calls)."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_calls = 0
    float_consts = 0
    complex_items = 0
    banned_imports = 0
    dyn_calls = 0
    banned_mods = {"numpy", "scipy", "mpmath", "random", "decimal", "cmath"}
    dyn_names = {"eval", "exec", "compile", "__import__"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_consts += 1
            elif isinstance(node.value, complex):
                complex_items += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "float":
                    float_calls += 1
                elif node.func.id == "complex":
                    complex_items += 1
                elif node.func.id in dyn_names:
                    dyn_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_mods:
                    banned_imports += 1
    return (float_calls, float_consts, complex_items, banned_imports, dyn_calls)


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    if p == 2:
        return True
    if p % 2 == 0:
        return False
    d = 3
    while d * d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def galetto_t(p: int, n: int) -> int:
    t = 0
    pw = 1
    while pw * p <= n:
        pw *= p
        t += 1
    return t


def is_galetto_index(p: int, n: int, d: int, i: int, h: int) -> bool:
    if i < 0 or h < 1:
        return False
    pi = p ** i
    if pi > n:
        return False
    qi = n // pi
    if h > qi:
        return False
    s = d + h
    for j in range(1, h + 1):
        if s == p * (d + j):
            return False
    return True


def galetto_generators(p: int, n: int, d: int) -> list[tuple[int, int, int, tuple[int, ...]]]:
    """Return sorted list of (degree, i, h, partition) for J_{n,d}."""
    t = galetto_t(p, n)
    out: list[tuple[int, int, int, tuple[int, ...]]] = []
    for i in range(t + 1):
        qi = n // (p ** i)
        for h in range(1, qi + 1):
            if is_galetto_index(p, n, d, i, h):
                deg = (p ** i) * (d + h)
                part = (d + h,) * (p ** i)
                out.append((deg, i, h, part))
    out.sort()
    return out


def mu_closed_form(p: int, n: int, d: int) -> int:
    t = galetto_t(p, n)
    total = 0
    for i in range(t + 1):
        qi = n // (p ** i)
        excluded = (d + qi) // p - d
        if excluded < 0:
            excluded = 0
        total += qi - excluded
    return total


def phi_q(part: tuple[int, ...]) -> Fraction:
    """Exact universal rational functional Phi(m_part) = (-1)^{l-1} (l-1)! / prod m_v!."""
    pos = [x for x in part if x > 0]
    if not pos:
        return Fraction(0)
    l = len(pos)
    cnt = Counter(pos)
    denom = 1
    for m in cnt.values():
        denom *= math.factorial(m)
    sign = 1 if ((l - 1) % 2 == 0) else -1
    return Fraction(sign * math.factorial(l - 1), denom)


def mul_e_k_int(lam: tuple[int, ...], k: int, n_vars: int) -> dict[tuple[int, ...], int]:
    """Exact integer expansion of e_k * m_lam in Z[x_1, ..., x_{n_vars}]^{S_{n_vars}}."""
    padded = tuple(sorted((x for x in lam if x > 0), reverse=True))
    if len(padded) > n_vars:
        return {}
    padded = padded + (0,) * (n_vars - len(padded))
    cnt = Counter(padded)
    vals = sorted(cnt.keys())
    out: dict[tuple[int, ...], int] = {}
    chosen: dict[int, int] = {}

    def rec(idx: int, rem: int) -> None:
        if idx == len(vals):
            if rem != 0:
                return
            mu_cnt: Counter[int] = Counter()
            for v in vals:
                r = chosen.get(v, 0)
                if cnt[v] - r > 0:
                    mu_cnt[v] += cnt[v] - r
                if r > 0:
                    mu_cnt[v + 1] += r
            fac = 1
            for w in mu_cnt:
                inc = chosen.get(w - 1, 0)
                if inc > 0:
                    fac *= math.comb(mu_cnt[w], inc)
            mu = tuple(sorted((w for w, c in mu_cnt.items() for _ in range(c) if w > 0), reverse=True))
            out[mu] = out.get(mu, 0) + fac
            return
        v = vals[idx]
        max_r = min(cnt[v], rem)
        for r in range(0, max_r + 1):
            chosen[v] = r
            rec(idx + 1, rem - r)
        chosen.pop(v, None)

    rec(0, k)
    return out


def mul_e_k_fp(sym_dict: dict[tuple[int, ...], int], k: int, n_vars: int, p: int) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for lam, val in sym_dict.items():
        vmod = val % p
        if vmod == 0:
            continue
        prod = mul_e_k_int(lam, k, n_vars)
        for mu, c in prod.items():
            nv = (out.get(mu, 0) + vmod * c) % p
            if nv == 0:
                out.pop(mu, None)
            else:
                out[mu] = nv
    return out


def trunc_partitions(total_deg: int, n_vars: int, d: int) -> list[tuple[int, ...]]:
    """All partitions of total_deg with length <= n_vars and leading part >= d + 1."""
    res: list[tuple[int, ...]] = []

    def rec(rem: int, mx: int, cur: list[int]) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        if len(cur) == n_vars:
            return
        lo = d + 1 if not cur else 1
        hi = min(rem, mx)
        for x in range(hi, lo - 1, -1):
            cur.append(x)
            rec(rem - x, x, cur)
            cur.pop()

    rec(total_deg, total_deg, [])
    return res


def all_partitions_bounded(total_deg: int, max_len: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []

    def rec(rem: int, mx: int, cur: list[int]) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        if len(cur) == max_len:
            return
        for x in range(min(rem, mx), 0, -1):
            cur.append(x)
            rec(rem - x, x, cur)
            cur.pop()

    rec(total_deg, total_deg, [])
    return res


def verify_generation_and_minimality(p: int, n: int, d: int, max_check_deg: int) -> dict[str, object]:
    """Verify over F_p[x_1..x_n]^{S_n} up to max_check_deg that:
    1) The ideal generated by J_{n,d} equals (I_{n,d})_D in every degree D <= max_check_deg.
    2) Every generator g in J_{n,d} of degree <= max_check_deg is NOT in (m_n * I_{n,d})_D.
    """
    gens = galetto_generators(p, n, d)
    by_deg: dict[int, list[tuple[int, int, int, tuple[int, ...]]]] = {}
    for g in gens:
        by_deg.setdefault(g[0], []).append(g)

    basis_by_deg: dict[int, list[dict[tuple[int, ...], int]]] = {}
    piv_by_deg: dict[int, dict[tuple[int, ...], dict[tuple[int, ...], int]]] = {}

    def add_row(deg: int, sdict: dict[tuple[int, ...], int]) -> bool:
        piv = piv_by_deg.setdefault(deg, {})
        drow = {k: v % p for k, v in sdict.items() if v % p != 0}
        while drow:
            c = max(drow)
            if c not in piv:
                inv = pow(drow[c], p - 2, p)
                row_norm = {cc: (vv * inv) % p for cc, vv in drow.items()}
                piv[c] = row_norm
                basis_by_deg.setdefault(deg, []).append(dict(row_norm))
                return True
            pv = piv[c]
            fac = drow[c]
            for cc, vv in pv.items():
                nv = (drow.get(cc, 0) - fac * vv) % p
                if nv == 0:
                    drow.pop(cc, None)
                else:
                    drow[cc] = nv
        return False

    min_deg = d + 1
    redundant = []
    dim_mismatches = []
    checked_gens = 0
    for deg in range(min_deg, max_check_deg + 1):
        # First span (m_n * J_{n,d})_deg
        for k in range(1, min(n, deg - min_deg) + 1):
            for b in basis_by_deg.get(deg - k, []):
                add_row(deg, mul_e_k_fp(b, k, n, p))
        # Check every generator of degree deg is linearly independent of (m_n * I)_deg
        for g in by_deg.get(deg, []):
            checked_gens += 1
            if not add_row(deg, {g[3]: 1}):
                redundant.append(list(g))
        # Compare dimension with full (I_{n,d})_deg
        expected_dim = len(trunc_partitions(deg, n, d))
        got_dim = len(basis_by_deg.get(deg, []))
        if got_dim != expected_dim:
            dim_mismatches.append((deg, got_dim, expected_dim))

    assert not redundant, f"Redundant generator for (p={p}, n={n}, d={d}): {redundant}"
    assert not dim_mismatches, f"Dimension mismatch for (p={p}, n={n}, d={d}): {dim_mismatches}"
    return {
        "p": p,
        "n": n,
        "d": d,
        "max_check_deg": max_check_deg,
        "total_mu": len(gens),
        "checked_gens": checked_gens,
        "all_gens_checked": checked_gens == len(gens),
        "degrees": [g[0] for g in gens],
    }


def verify_psi_homomorphism(p: int, n: int, i: int, h: int) -> dict[str, int]:
    """Exhaustively check psi_{n,i,h}(m_lam) = m_mu if lam = mu^{p^i} else 0
    and psi_{n,i,h}(e_k) = e_{k/p^i} if p^i | k and k <= h*p^i else 0
    by direct monomial substitution over F_p.
    """
    pi = p ** i
    assert h * pi <= n

    def apply_psi(part: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        padded = part + (0,) * (n - len(part))
        out: dict[tuple[int, ...], int] = {}
        for exp in set(itertools.permutations(padded)):
            if any(exp[c] != 0 for c in range(h * pi, n)):
                continue
            ys = tuple(sum(exp[a * pi:(a + 1) * pi]) for a in range(h))
            out[ys] = (out.get(ys, 0) + 1) % p
        return {k: v for k, v in out.items() if v != 0}

    def target_m_y(mu: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        padded = mu + (0,) * (h - len(mu))
        res: dict[tuple[int, ...], int] = {}
        for perm in set(itertools.permutations(padded)):
            ys = tuple(x * pi for x in perm)
            res[ys] = 1
        return res

    checked_m = 0
    max_deg = 5 if n <= 6 else 4
    for deg in range(1, max_deg + 1):
        for lam in all_partitions_bounded(deg, n):
            got = apply_psi(lam)
            cnt = Counter(lam)
            if all(w % pi == 0 for w in cnt.values()) and len(lam) <= h * pi:
                mu = tuple(sorted((v for v, w in cnt.items() for _ in range(w // pi)), reverse=True))
                exp = target_m_y(mu)
            else:
                exp = {}
            assert got == exp, f"psi mismatch p={p} n={n} i={i} h={h} lam={lam}: {got} vs {exp}"
            checked_m += 1

    # Also verify elementary symmetric polynomials e_1..e_n
    checked_e = 0
    for k in range(1, n + 1):
        ek = (1,) * k
        got = apply_psi(ek)
        if k % pi == 0 and k <= h * pi:
            exp = target_m_y((1,) * (k // pi))
        else:
            exp = {}
        assert got == exp, f"psi(e_{k}) mismatch p={p} n={n} i={i} h={h}"
        checked_e += 1

    return {"p": p, "n": n, "i": i, "h": h, "checked_m": checked_m, "checked_e": checked_e}


def verify_phi_identities() -> dict[str, int]:
    """Verify Phi(e_k * m_lam) = 0 in exact Q, Chu-Vandermonde cancellation,
    and Bezout p-integrality criterion."""
    # 1. Signed Chu-Vandermonde: sum_{b=0}^k (-1)^b C(r+b-1, b) C(r, k-b) = 0 for r>=1, k>=1
    cv_checked = 0
    for r in range(1, 25):
        for k in range(1, 25):
            s = sum(((-1) ** b) * math.comb(r + b - 1, b) * math.comb(r, k - b) for b in range(k + 1))
            assert s == 0, f"Chu-Vandermonde failed at r={r}, k={k}: {s}"
            cv_checked += 1

    # 2. Exact Phi(e_k * m_lam) = 0 over Q for all lam with 1 <= len(lam), k >= 1, deg <= 10
    phi_eq_checked = 0
    for deg in range(1, 10):
        for lam in all_partitions_bounded(deg, deg):
            r = len(lam)
            for k in range(1, 11 - deg):
                prod = mul_e_k_int(lam, k, r + k)
                val = sum(Fraction(c) * phi_q(mu) for mu, c in prod.items())
                assert val == 0, f"Phi(e_{k}*m_{lam}) = {val} != 0"
                phi_eq_checked += 1

    # 3. Exact p-integrality: gcd(m_v) * Phi(m_mu) is an integer, and p does not divide
    # gcd(m_v) whenever (p, d, h) satisfies Galetto's condition.
    int_checked = 0
    for p in [2, 3, 5, 7, 11]:
        for d in range(0, 8):
            for h in range(1, 11):
                if d + h > 13:
                    continue
                if any(d + h == p * (d + j) for j in range(1, h + 1)):
                    continue
                s = d + h
                for mu in trunc_partitions(s, h, d):
                    val = phi_q(mu)
                    cnt = Counter(mu)
                    g = 0
                    for m in cnt.values():
                        g = math.gcd(g, m)
                    scaled = val * g
                    assert scaled.denominator == 1, f"Bezout integrality failed at {mu}"
                    assert g % p != 0, f"p={p} divides gcd={g} at mu={mu} (d={d}, h={h})"
                    assert val.denominator % p != 0, f"p={p} divides denom at {mu}"
                    int_checked += 1

    return {
        "chu_vandermonde_pairs": cv_checked,
        "phi_vanishing_pairs": phi_eq_checked,
        "p_integrality_partitions": int_checked,
    }


def verify_combinatorial_lemmas() -> dict[str, int]:
    """Verify degree distinctness, closed-form mu(I_{n,d}), Frobenius trimming,
    d=0 identity, and sharp p > n threshold over all primes p <= 29, 1 <= n <= 50, 0 <= d <= 20."""
    primes = [p for p in range(2, 30) if is_prime(p)]
    triples = 0
    max_mu = 0
    for p in primes:
        for n in range(1, 51):
            for d in range(0, 21):
                gens = galetto_generators(p, n, d)
                degs = [g[0] for g in gens]
                assert len(degs) == len(set(degs)), f"Duplicate degree at (p={p},n={n},d={d})"
                cf = mu_closed_form(p, n, d)
                assert len(gens) == cf, f"mu mismatch at (p={p},n={n},d={d}): {len(gens)} vs {cf}"
                if d == 0:
                    assert cf == n, f"d=0 mismatch at (p={p},n={n}): {cf} vs {n}"
                if p > n:
                    assert cf == n, f"p>n mismatch at (p={p},n={n},d={d}): {cf} vs {n}"
                    assert [g[0] for g in gens] == list(range(d + 1, d + n + 1))
                elif d >= 1:
                    assert (1, 1) in {(g[1], g[2]) for g in gens}, f"m_{{(d+1)^p}} missing at (p={p},n={n},d={d})"
                if d >= 1 and d * (p - 1) >= n:
                    t_loc = galetto_t(p, n)
                    assert cf == sum(n // (p ** i) for i in range(t_loc + 1)), f"large-d mu failed at (p={p},n={n},d={d})"
                # Frobenius trimming check: every d+h (1<=h<=n//p^i) is p^k*(d+h0) for some valid h0
                t = galetto_t(p, n)
                for i in range(t + 1):
                    qi = n // (p ** i)
                    for h in range(1, qi + 1):
                        cur = d + h
                        while cur % p == 0 and (cur // p) >= d + 1:
                            cur //= p
                        h0 = cur - d
                        assert 1 <= h0 <= h and is_galetto_index(p, n, d, i, h0)
                if cf > max_mu:
                    max_mu = cf
                triples += 1
    return {"primes_count": len(primes), "triples_checked": triples, "max_mu_seen": max_mu}


def verify_binomial_divisibility() -> dict[str, int]:
    checked = 0
    for p in [2, 3, 5, 7, 11]:
        for i in range(1, 5):
            pi = p ** i
            if pi > 64:
                continue
            for w in range(1, pi):
                assert math.comb(pi, w) % p == 0
                checked += 1
    return {"pairs_checked": checked}


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    audit = ast_audit(self_path)
    assert audit == (0, 0, 0, 0, 0), f"AST audit failed: {audit}"

    # Full exact linear-algebra checks of generation + minimality over F_p
    full_cases = [
        (2, 1, 0, 6), (2, 1, 1, 6), (2, 1, 2, 6),
        (2, 2, 0, 6), (2, 2, 1, 6), (2, 2, 2, 8), (2, 2, 3, 10),
        (2, 3, 0, 6), (2, 3, 1, 6), (2, 3, 2, 8),
        (2, 4, 0, 6), (2, 4, 1, 8), (2, 4, 2, 10),
        (2, 5, 0, 6), (2, 5, 1, 8), (2, 5, 2, 10),
        (2, 6, 0, 6), (2, 6, 1, 8), (2, 6, 2, 10),
        (2, 7, 0, 8), (2, 7, 1, 8),
        (2, 8, 1, 10),
        (3, 1, 0, 6), (3, 1, 1, 6),
        (3, 2, 1, 6),
        (3, 3, 0, 6), (3, 3, 1, 8), (3, 3, 2, 10),
        (3, 4, 0, 6), (3, 4, 1, 8),
        (3, 5, 1, 8),
        (3, 6, 1, 9),
        (5, 4, 1, 8),
        (5, 5, 0, 6), (5, 5, 1, 10),
        (7, 7, 1, 14),
    ]
    # Note: (2, 7, 1, 8) checks ALL 7 generators of Galetto's Example (max deg 8)!
    # (2, 4, 2, 10) checks ALL generators up to deg 10 (max deg 8)!
    # (3, 3, 1, 8) checks ALL generators (max deg 6)!
    # (5, 5, 1, 10) checks ALL generators (max deg 10)!
    # (7, 7, 1, 14) checks ALL generators (max deg 14)!
    fp_results = [verify_generation_and_minimality(p, n, d, md) for (p, n, d, md) in full_cases]

    psi_cases = [
        (2, 4, 1, 1), (2, 4, 1, 2), (2, 5, 1, 2), (2, 4, 2, 1), (2, 6, 1, 3),
        (3, 6, 1, 1), (3, 6, 1, 2), (3, 3, 1, 1),
        (5, 5, 1, 1),
    ]
    psi_results = [verify_psi_homomorphism(p, n, i, h) for (p, n, i, h) in psi_cases]

    phi_res = verify_phi_identities()
    comb_res = verify_combinatorial_lemmas()
    binom_res = verify_binomial_divisibility()

    # Exact worked-table summary for paper/main.tex parity check
    worked_table = []
    for p, n, d in [
        (2, 4, 0), (2, 4, 1), (2, 7, 1), (2, 8, 1), (2, 9, 2),
        (3, 3, 1), (3, 6, 1), (3, 9, 1), (3, 10, 2),
        (5, 5, 1), (5, 10, 1), (7, 7, 1),
    ]:
        gens = galetto_generators(p, n, d)
        by_i: dict[int, list[str]] = {}
        for deg, i, h, _ in gens:
            by_i.setdefault(i, []).append(f"({d+h})^{p**i}" if i > 0 else f"({d+h})")
        worked_table.append({
            "p": p,
            "n": n,
            "d": d,
            "t": galetto_t(p, n),
            "mu": len(gens),
            "degrees": [g[0] for g in gens],
            "by_i": {str(k): v for k, v in sorted(by_i.items())},
        })

    # Exact dual witness table for paper/main.tex
    dual_table = []
    for h, d in [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)]:
        s = d + h
        entries = []
        for mu in trunc_partitions(s, h, d):
            v = phi_q(mu)
            entries.append({"part": list(mu), "phi": f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator)})
        dual_table.append({"h": h, "d": d, "s": s, "entries": entries})

    cert = {
        "schema": "galetto-truncated-symmetric-cert-v1",
        "ast_audit": list(audit),
        "fp_verification_cases": fp_results,
        "psi_verification_cases": psi_results,
        "phi_identities": phi_res,
        "combinatorial_lemmas": comb_res,
        "binomial_divisibility": binom_res,
        "worked_table": worked_table,
        "dual_table": dual_table,
    }

    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    out_path = self_path.parent / "results" / "certificate.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    if "--check" in sys.argv:
        existing = out_path.read_text(encoding="utf-8")
        assert existing == payload, "Certificate mismatch on replay!"
    else:
        out_path.write_text(payload, encoding="utf-8")

    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"VERIFY_OK AST_AUDIT={audit} FP_CASES={len(fp_results)} TRIPLES={comb_res['triples_checked']} SHA256={sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
