# Galetto's Conjecture on Minimal Generators of Truncated Symmetric Polynomials

Complete unconditional proof of the conjecture of Federico Galetto (*J. Pure Appl. Algebra* **221** (2017), no. 2, 276-285; arXiv:1011.6068) characterizing minimal homogeneous generating sets of the ideal of truncated symmetric polynomials

$$I_{n,d} = (x_1^{d+1}, \dots, x_n^{d+1})R \cap R^{\mathfrak{S}_n} \subseteq R^{\mathfrak{S}_n}$$

over every field $\mathbb{F}$ of prime characteristic $p > 0$, for all integers $n \ge 1$ and $d \ge 0$.

Author: Lluis Eriksson (MIT License).

## Main Results

1. **Theorem 1.3 (Galetto's Conjecture):** $\mathcal{J}_{n,d} = \bigcup_{i=0}^{t} \mathcal{J}_{n,d,i}$ is a minimal homogeneous generating set of $I_{n,d}$ in $R^{\mathfrak{S}_n}$ (both inclusion-minimal and minimum cardinality), with strictly pairwise distinct generator degrees.
2. **Corollary 1.4 (Exact $\mu(I_{n,d})$ and $\beta_{0,D}$):** $\beta_{0,D}(I_{n,d}) \in \{0,1\}$ and
   $$\mu(I_{n,d}) = \sum_{i=0}^{t} \Bigl(q_i - \max\bigl(0, \lfloor(d+q_i)/p\rfloor - d\bigr)\Bigr),$$
   with $\mu(I_{n,0}) = n$, $\mu(I_{n,d}) = n$ for $p > n$, and stabilization $\mu(I_{n,d}) = \sum_{i=0}^t \lfloor n/p^i \rfloor$ for $d(p-1) \ge n$.
3. **Corollary 1.5 (Sharp threshold):** For $d \ge 1$, $\{m_{(d+1)},\dots,m_{(d+n)}\}$ generates $I_{n,d}$ if and only if $\operatorname{char}(\mathbb{F}) = 0$ or $\operatorname{char}(\mathbb{F}) > n$, sharpening Adem-Reichstein's $p > n!$.

## Verification Layers

The proof in `paper/main.tex` (`paper/main.pdf`) is completely analytical and self-contained by hand; no step depends on computation. The repository provides four independent machine-verification layers:

- **Layer 1 (exact zero-float):** `python verify_zero_float.py --check` (AST audit `(0,0,0,0,0)`, exact $\mathbb{F}_p$ generation and minimality checks for 36 triples, direct $\psi_{n,i,h}$ checks, exact $\mathbb{Q}$ checks of $\Phi$ and $p$-integrality, 10,500 combinatorial triples, byte-identical replay of `results/certificate.json`).
- **Layer 2 (60-digit cross-check):** `python hp_check.py`.
- **Layer 3 (pytest suite):** `pytest -v -W error`.
- **Layer 4 (Lean 4.36.0 Pure-`Init`):** `cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh GalettoTruncSym` (49 combinatorial/arithmetic theorems, axioms strictly within `{propext, Quot.sound}`, zero Mathlib, zero `Classical.choice`, zero `sorry`). Note that the Lean module does not formalize multivariate polynomial rings or $R^{\mathfrak{S}_n}$; those algebraic steps are proved analytically in `paper/main.tex`.
- **TeX parity & hygiene:** `python scripts/check_tex_parity.py`.
- **Integrity:** `sha256sum -c SHA256SUMS`.
