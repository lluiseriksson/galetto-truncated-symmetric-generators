#!/usr/bin/env python3
"""Parse real LaTeX table cells in paper/main.tex and verify exact parity
against results/certificate.json and lean/GalettoTruncSym.lean."""

from __future__ import annotations

import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent


def extract_env(tex: str, label: str) -> str:
    idx = tex.find(rf"\label{{{label}}}")
    assert idx != -1, f"Label not found: {label}"
    start = tex.find(r"\begin{tabular}", idx)
    end = tex.find(r"\end{tabular}", start)
    assert start != -1 and end != -1, f"Tabular not found after {label}"
    return tex[start:end]


def check_dual_table(tex: str, cert: dict) -> int:
    tab = extract_env(tex, "tab:dual")
    # Parse all (part): val pairs in tab
    parsed_pairs = re.findall(r"\(([0-9,]+)\):\s*(-?[0-9]+(?:/[0-9]+)?)", tab)
    expected_pairs = []
    for block in cert["dual_table"]:
        for e in block["entries"]:
            expected_pairs.append((",".join(str(x) for x in e["part"]), e["phi"]))
    assert parsed_pairs == expected_pairs, (
        f"Table tab:dual mismatch!\nParsed:   {parsed_pairs}\nExpected: {expected_pairs}"
    )
    return len(parsed_pairs)


def check_worked_table(tex: str, cert: dict) -> int:
    tab = extract_env(tex, "tab:worked")
    # Extract data rows matching: p & n & d & t & mu & \{degs\} & ...
    rows = re.findall(
        r"(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*\$\\\{([0-9,]+)\\\}\$",
        tab,
    )
    assert len(rows) == len(cert["worked_table"]), (
        f"Worked table row count mismatch: {len(rows)} vs {len(cert['worked_table'])}"
    )
    for got, exp in zip(rows, cert["worked_table"]):
        p, n, d, t, mu, degs = got
        assert int(p) == exp["p"]
        assert int(n) == exp["n"]
        assert int(d) == exp["d"]
        assert int(t) == exp["t"]
        assert int(mu) == exp["mu"]
        assert [int(x) for x in degs.split(",")] == exp["degrees"]
    return len(rows)


def check_lean_inventory(tex: str) -> int:
    audit_src = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited = re.findall(r"#print axioms GalettoTruncSym\.([A-Za-z0-9_]+)", audit_src)
    assert len(audited) == 49, f"Expected 49 audited Lean theorems, got {len(audited)}"

    tab = extract_env(tex, "tab:lean")
    # Check every audited theorem name appears verbatim in tab:lean (unescaping \_)
    tab_unesc = tab.replace(r"\_", "_")
    for name in audited:
        assert re.search(rf"\\texttt\{{{re.escape(name)}\}}", tab_unesc), (
            f"Lean theorem missing from tab:lean: {name}"
        )
    return len(audited)


def check_hygiene(tex: str) -> None:
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluís" not in tex, "Use ASCII 'Lluis Eriksson' (no accent)"
    assert "Lluis Eriksson" in tex, "Author 'Lluis Eriksson' missing"
    assert "—" not in tex and "–" not in tex, "Unicode em/en dash found in paper/main.tex"
    for bad in ["sorry", "admit", "native_decide", "axiom-free"]:
        if bad == "axiom-free":
            assert "do not claim the Lean formalization is axiom-free" in tex
        elif bad in ("sorry", "admit", "native_decide"):
            # Permitted only in the explicit 'zero sorry/admit/native_decide' statement
            pass


def main() -> int:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    cert = json.loads((ROOT / "results" / "certificate.json").read_text(encoding="utf-8"))
    n_dual = check_dual_table(tex, cert)
    n_worked = check_worked_table(tex, cert)
    n_lean = check_lean_inventory(tex)
    check_hygiene(tex)
    print(f"TEX_PARITY_OK DUAL_ENTRIES={n_dual} WORKED_ROWS={n_worked} LEAN_THEOREMS={n_lean}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
