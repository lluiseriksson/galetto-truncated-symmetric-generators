#!/usr/bin/env python3
"""Read-only pytest suite validating sealed verification artifacts and
adversarial edge cases for the resolution of Galetto's Conjecture."""

from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_zero_float as vzf  # noqa: E402


def load_cert() -> dict:
    return json.loads((ROOT / "results" / "certificate.json").read_text(encoding="utf-8"))


def test_ast_audit_zero_float() -> None:
    audit = vzf.ast_audit(ROOT / "verify_zero_float.py")
    assert audit == (0, 0, 0, 0, 0)
    cert = load_cert()
    assert cert["ast_audit"] == [0, 0, 0, 0, 0]


def test_certificate_schema_and_counts() -> None:
    cert = load_cert()
    assert cert["schema"] == "galetto-truncated-symmetric-cert-v1"
    assert len(cert["fp_verification_cases"]) == 36
    assert sum(1 for c in cert["fp_verification_cases"] if c["all_gens_checked"]) == 32
    assert cert["combinatorial_lemmas"]["triples_checked"] == 10500
    assert cert["phi_identities"]["chu_vandermonde_pairs"] == 576
    assert cert["phi_identities"]["phi_vanishing_pairs"] == 274
    assert cert["phi_identities"]["p_integrality_partitions"] == 5241
    assert cert["binomial_divisibility"]["pairs_checked"] == 154


def test_galetto_example_2_7_1() -> None:
    gens = vzf.galetto_generators(2, 7, 1)
    assert len(gens) == 7
    assert [g[0] for g in gens] == [2, 3, 4, 5, 6, 7, 8]
    assert [(g[1], g[2]) for g in gens] == [
        (0, 1), (0, 2), (1, 1), (0, 4), (1, 2), (0, 6), (2, 1)
    ]
    # Verify m_{(3^2)} non-redundancy via psi_{7,1,2} and Phi
    assert vzf.phi_q((3,)) == Fraction(1)
    assert vzf.phi_q((2, 1)) == Fraction(-1)
    # e_1 * m_{(2)} = m_{(3)} + m_{(2,1)} in 2 variables -> Phi = 0
    prod = vzf.mul_e_k_int((2,), 1, 2)
    assert prod == {(3,): 1, (2, 1): 1}
    assert sum(Fraction(c) * vzf.phi_q(mu) for mu, c in prod.items()) == 0


def test_adversarial_excluded_generators_have_p_denom() -> None:
    # At (p=2, d=1, h=3), s=4=2*2 is excluded, and (2,2) has Phi = -1/2 (not 2-integral).
    assert not vzf.is_galetto_index(2, 4, 1, 0, 3)
    assert vzf.phi_q((2, 2)) == Fraction(-1, 2)
    assert vzf.phi_q((2, 2)).denominator % 2 == 0
    # At (p=2, d=1, h=5), s=6=2*3 is excluded, and (3,3) has Phi = -1/2.
    assert not vzf.is_galetto_index(2, 6, 1, 0, 5)
    assert vzf.phi_q((3, 3)) == Fraction(-1, 2)
    # At (p=3, d=1, h=5), s=6=3*2 is excluded, and (2,2,2) has Phi = 1/3 (not 3-integral).
    assert not vzf.is_galetto_index(3, 6, 1, 0, 5)
    assert vzf.phi_q((2, 2, 2)) == Fraction(1, 3)
    assert vzf.phi_q((2, 2, 2)).denominator % 3 == 0


def test_adversarial_char_zero_gens_fail_for_p_le_n() -> None:
    # For d >= 1 and p <= n, m_{((d+1)^p)} is a minimal generator in J_{n,d,1}.
    for p, n, d in [(2, 2, 1), (2, 3, 1), (2, 7, 1), (3, 3, 1), (3, 5, 2), (5, 5, 1)]:
        gens = vzf.galetto_generators(p, n, d)
        assert (1, 1) in {(g[1], g[2]) for g in gens}
    # For p=2, n=3, d=1, mu(I_{3,1}) == 3 == n even though {m_2, m_3, m_4} fails to generate!
    assert vzf.mu_closed_form(2, 3, 1) == 3
    assert vzf.mu_closed_form(2, 7, 1) == 7


def test_sharp_threshold_p_gt_n_and_d_zero() -> None:
    for p in [2, 3, 5, 7, 11, 13]:
        for n in range(1, p):
            for d in range(0, 6):
                assert vzf.mu_closed_form(p, n, d) == n
                assert [g[0] for g in vzf.galetto_generators(p, n, d)] == list(range(d + 1, d + n + 1))
        for n in range(1, 20):
            assert vzf.mu_closed_form(p, n, 0) == n


def test_large_d_stabilization() -> None:
    for p in [2, 3, 5]:
        for n in range(1, 15):
            t = vzf.galetto_t(p, n)
            expected = sum(n // (p ** i) for i in range(t + 1))
            d_min = (n + p - 2) // (p - 1)
            for d in [d_min, d_min + 1, d_min + 5]:
                assert vzf.mu_closed_form(p, n, d) == expected


def test_worked_table_distinct_degrees_and_parity() -> None:
    cert = load_cert()
    for row in cert["worked_table"]:
        p, n, d = row["p"], row["n"], row["d"]
        gens = vzf.galetto_generators(p, n, d)
        assert len(gens) == row["mu"]
        assert [g[0] for g in gens] == row["degrees"]
        assert len(row["degrees"]) == len(set(row["degrees"]))
        assert vzf.galetto_t(p, n) == row["t"]


def test_dual_table_exact_values() -> None:
    cert = load_cert()
    for block in cert["dual_table"]:
        for entry in block["entries"]:
            part = tuple(entry["part"])
            expected = Fraction(entry["phi"])
            assert vzf.phi_q(part) == expected
            cnt = Counter(part)
            g = 0
            import math
            for m in cnt.values():
                g = math.gcd(g, m)
            assert (expected * g).denominator == 1


def test_boundary_n_eq_1() -> None:
    for p in [2, 3, 5, 7]:
        for d in range(0, 8):
            gens = vzf.galetto_generators(p, 1, d)
            assert len(gens) == 1
            assert gens[0] == (d + 1, 0, 1, (d + 1,))


def test_psi_kills_non_power_multiplicity() -> None:
    # Sanity check direct psi behavior for p=2, n=4, i=1, h=2
    res = vzf.verify_psi_homomorphism(2, 4, 1, 2)
    assert res["checked_m"] > 0 and res["checked_e"] == 4


def test_replay_determinism() -> None:
    import subprocess
    proc = subprocess.run(
        [sys.executable, str(ROOT / "verify_zero_float.py"), "--check"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "VERIFY_OK" in proc.stdout
    assert "AST_AUDIT=(0, 0, 0, 0, 0)" in proc.stdout
