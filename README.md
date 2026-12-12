# Fixed Points of Compositions of Monotone Polynomials

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25110288.svg)](https://doi.org/10.5281/zenodo.25110288)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-blue.svg)](LICENSE)
[![Paper License: CC BY 4.0](https://img.shields.io/badge/Paper%20License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--0915--1481-A6CE39)](https://orcid.org/0009-0002-0915-1481)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))  
**Paper PDF:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))

## Summary of Results

This repository resolves the open problem posed by Jack Stade in Section 5.5 of *Dagstuhl Seminar 25372: Precision in Geometric Algorithms* (*Dagstuhl Reports*, Vol. 15, Issue 9, pp. 35–36, 2026) on the maximum number of real fixed points of compositions of strictly monotone real polynomials, together with Lean 4 formalizations and exact rational Sturm/interval verifiers.

1. **Exact Fixed-Point Maximum for Any Composition (Theorem 1):**
   For real polynomials $p_1, \dots, p_k$ of positive odd degrees $d_1, \dots, d_k$ (at least one $d_i \ge 3$) with $p_i'(x) > 0$ on all of $\mathbb{R}$ (or even $p_i'(x) \ge 0$), the composition $H = p_k \circ \cdots \circ p_1$ satisfies
   $$\sum_{\substack{a \in \mathbb{R} \\ H(a)=a}} \operatorname{ord}_a(H - \mathrm{id}) \;\le\; 1 + \sum_{i=1}^k (d_i - 1),$$
   and this bound is **sharply attained with rational coefficients** and strictly positive derivatives for every admissible degree tuple. In particular:
   - For two degree-$d$ factors ($d \ge 3$ odd): $N(d) = 2d - 1$ (confirming $N(3) = 5$, and yielding $N(5) = 9$, $N(7) = 13$, $N(9) = 17$, $N(11) = 21$).
   - For $k$ monotone cubics: $\max \#\mathrm{Fix}_\mathbb{R}(p_k \circ \cdots \circ p_1) = 2k + 1$.
   - The upper bound uses a self-contained Cauchy-estimate proof of Fatou's attracting-basin lemma via covering disk lifting, charging each attracting real fixed point to a conjugate pair of critical points of a factor.
   - Sharp rational attainment uses Brouwer's fixed-point theorem on a truncated gap simplex with an explicit Legendre $L^2$-norm lower bound.
2. **Independent Elementary Cubic Proof (Proposition 3.1):**
   An independent real-variable proof of $N(3) \le 5$ via completed squares, Rolle's theorem, and Descartes' rule of signs on $A u^5 - 5 B u + 6 B a$.
3. **Two-Chain Intersections $F(x) = G(x)$ (Proposition 5.1):**
   For distinct compositions of $k$ and $j$ strictly monotone cubics: an explicit all-length rational family achieving $4k - 1$ simple intersections (backed by a $512$-cell unrounded rational interval certificate), exact $I(2,1) = 5$, sharp depth-$2$ tangent and local bound $7$, global dichotomy $I(2,2) \in \{7, 9\}$, and sub-$3^k$ contour bounds ($7, 19, 55$ for tangents at depths $2, 3, 4$).

## Lean 4 Formalization (`lean/`, 1,309 lines total)

All Lean 4 files compile against Lean `v4.33.1` + Mathlib `v4.33.1` with **0 errors**, **0 `sorry`**, **0 `native_decide`**, and **0 custom axioms** (all 23 `#print axioms` checks report strictly `[propext, Classical.choice, Quot.sound]`):

| File | Lines | Formalized Content |
|---|---:|---|
| [`lean/GeneralUpperBound.lean`](lean/GeneralUpperBound.lean) | 601 | Unconditional `Stade.fatou_attracting_lemma` (complex disk lifting + Cauchy derivative estimate), conjugate critical-value charging, simple-root alternation, constant-shift perturbation for multiple roots, finiteness, and `general_upper_bound` ($1 + \sum_i (d_i - 1)$), plus `uniform_degree_upper_bound` and `two_factor_upper_bound` ($2d-1$). |
| [`lean/CubicSharp.lean`](lean/CubicSharp.lean) | 365 | Independent Rolle + Descartes proof of `cubic_comp_fixedPoints_le_five` and explicit rational witness `cubic_comp_fixedPoints_attains_five`. |
| [`lean/Witnesses.lean`](lean/Witnesses.lean) | 295 | Strict monotonicity and exact rational sign-change lower bounds `N_3_5_ge_7`, `N_5_5_ge_9`, `N_7_7_ge_13`. |
| [`lean/ExactCounts.lean.in`](lean/ExactCounts.lean.in) | 48 | Combined `IsGreatest` theorems `exact_3_3` ($=5$), `exact_3_5` ($=7$), `exact_5_5` ($=9$), `exact_7_7` ($=13$). |

### Scope & Trust-Boundary Disclosure
- **Kernel-checked in Lean 4:** The general distinct-real-fixed-point upper bound for all strictly monotone lists (including the complex-analytic Fatou lemma), the independent elementary cubic proof, and exact `IsGreatest` sharpness for $(3,3), (3,5), (5,5), (7,7)$.
- **Paper proof + exact Python rational/Sturm verification (not yet formalized in Lean 4):** The general Brouwer rational attainment theorem (Theorem 1(b)), the real-multiplicity strengthening (Proposition 2.3), and the two-chain intersection bounds (Proposition 5.1).
- **AI-assisted workflow transparency:** This project was developed with AI-assisted mathematical exploration, proof drafting, Python verification scripting, and Lean 4 formalization. Peer inspection of both the manuscript and Lean definitions is warmly welcome.

## Reproduction Commands

### 1. Exact Integer Sturm Verification (Zero External Dependencies)
```bash
python3 scripts/verify_exact_sturm.py
```
Checks all 12 witnesses in `data/witnesses.json` and `data/additional_witnesses.json` (`(3,3)→5`, `(3,5)→7`, `(5,5)→9`, `(7,7)→13`, `(9,9)→17`, `(3,3,3)→7`, `(3,3,3,3)→9`, plus boundary cubics) using pure Python `fractions.Fraction` / primitive-integer pseudo-remainder Sturm sequences.

### 2. SymPy Sturm, 512-Cell Interval, and Two-Chain Verification
```bash
python3 scripts/verify.py data/witnesses.json data/additional_witnesses.json
python3 scripts/bands.py
python3 scripts/verify_two_chain.py
```

### 3. Lean 4 Kernel & Axiom Verification
```bash
# Inside a Lean v4.33.1 project with Mathlib v4.33.1 built:
cd lean && lake exe cache get && ./verify_lean.sh
# Or point MATHLIB_PROJECT to an existing Mathlib v4.33.1 checkout:
MATHLIB_PROJECT=/path/to/mathlib-v4.33.1 ./lean/verify_lean.sh
```

## Integrity Checksums

Verify tracked artifacts against [`SHA256SUMS`](SHA256SUMS):
```bash
shasum -a 256 -c SHA256SUMS
```
