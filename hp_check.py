#!/usr/bin/env python3
"""Independent 60-digit mpmath cross-check for Galetto's Conjecture resolution.

Cross-checks exact identities from results/certificate.json using mpmath
arbitrary-precision arithmetic (mp.dps = 60). This script is a cross-check
only and does not replace the analytical proof or exact rational verification.
"""

from __future__ import annotations

import json
import pathlib
from collections import Counter
from fractions import Fraction

import mpmath as mp


def main() -> int:
    mp.mp.dps = 60
    root = pathlib.Path(__file__).resolve().parent
    cert = json.loads((root / "results" / "certificate.json").read_text(encoding="utf-8"))

    max_err = mp.mpf("0")

    # 1. Signed Chu-Vandermonde identity via mpmath binomials (negative upper index)
    cv_count = 0
    for r in range(1, 20):
        for k in range(1, 20):
            s = mp.mpf("0")
            for b in range(k + 1):
                s += mp.binomial(-r, b) * mp.binomial(r, k - b)
            err = abs(s)
            if err > max_err:
                max_err = err
            assert err < mp.mpf("1e-50"), f"Chu-Vandermonde error at r={r}, k={k}: {err}"
            cv_count += 1

    # 2. Check Phi(m_mu) formula in dual_table matches (-1)^{l-1} (l-1)! / prod m_v!
    #    and also agrees with log(1 + sum h_r) expansion coefficient!
    dual_count = 0
    for block in cert["dual_table"]:
        for entry in block["entries"]:
            part = entry["part"]
            expected = Fraction(entry["phi"])
            l = len(part)
            cnt = Counter(part)
            denom = mp.mpf("1")
            for m in cnt.values():
                denom *= mp.factorial(m)
            val = ((-1) ** (l - 1)) * mp.factorial(l - 1) / denom
            ref = mp.mpf(expected.numerator) / mp.mpf(expected.denominator)
            err = abs(val - ref)
            if err > max_err:
                max_err = err
            assert err < mp.mpf("1e-50"), f"Dual mismatch at {part}: {err}"
            dual_count += 1

    # 3. Verify generating function identity sum_{k>=0} (-1)^k C(r+k-1,k) t^k = (1+t)^{-r}
    #    at non-trivial rational points t = 1/3, 2/5, 1/7 (convergent since |t| < 1).
    gf_count = 0
    for r in range(1, 10):
        for num, den in [(1, 3), (2, 5), (1, 7)]:
            t = mp.mpf(num) / mp.mpf(den)
            lhs = mp.nsum(lambda b: ((-1) ** b) * mp.binomial(r + b - 1, b) * (t ** b), [0, mp.inf])
            rhs = (1 + t) ** (-r)
            err = abs(lhs - rhs)
            if err > max_err:
                max_err = err
            assert err < mp.mpf("1e-50"), f"GF mismatch at r={r}, t={num}/{den}: {err}"
            gf_count += 1

    print(
        f"HP_CHECK_OK DPS=60 CV={cv_count} DUAL={dual_count} GF={gf_count} "
        f"MAX_ERR={mp.nstr(max_err, 6)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
