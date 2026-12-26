# The sharp constant in the geometric rigidity estimate for orientation-preserving deformations with fixed boundary

[![Verify](https://github.com/ssong26/Geometric_Rigidity/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/Geometric_Rigidity/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25648200-blue)](https://doi.org/10.5281/zenodo.25648200)

Siyuan Song. Paper: [`paper/rigidity_constant.pdf`](paper/rigidity_constant.pdf), source [`paper/rigidity_constant.tex`](paper/rigidity_constant.tex).

Preprint: Zenodo, version v1.0.0, <https://doi.org/10.5281/zenodo.25648200>

## Results

Let Ω be a bounded open subset of ℝⁿ, n ≥ 2, and let u = x on ∂Ω in the sense u − x ∈ W₀^{1,n}(Ω).

1. **Orientation-preserving deformations.** If det ∇u ≥ 0 almost everywhere, then

       ∫ |∇u − I|² dx  ≤  (1 + √(n−1)) ∫ dist²(∇u, SO(n)) dx.

   Equality holds only for u = x. The constant is sharp, even among smooth diffeomorphisms that equal the identity near the
   boundary. It is 2 for n = 2 and 1 + √2 ≈ 2.414 for n = 3.
2. **Volume-preserving deformations.** If det ∇u = 1 almost everywhere (here u − x ∈ W₀^{1,2}(Ω) is enough), the sharp constant is

       M_n = sup (Σ vᵢ² − n) / Σ (vᵢ − 1)²   over all vᵢ > 0 with Π vᵢ = 1, v ≠ (1, …, 1).

   M_2 = 2, and 2 < M_n < 1 + √(n−1) for n ≥ 3. M_3 = (18 + 3√3)/11 ≈ 2.109.
3. **Consequences.** The constant in the estimate of Friesecke, James and Müller is at least 1 + √(n−1) for every bounded
   Lipschitz domain, and at least 8/3 for n = 3. The factor 2 of the linear theory is recovered for uniformly small strain.

The paper discusses the relation to earlier work, in particular to Kohn (1982), Lewicka and Müller (2016), and Dacorogna and
Tanteri (2002).

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `lean/` | Lean 4 formalization of the results; see [`lean/README.md`](lean/README.md) for the exact scope |
| `lean_second/` | a second Lean formalization, written by another AI system without access to the first; see [`lean_second/README.md`](lean_second/README.md) |
| `checks/` | numerical and symbolic checks; they are not part of the proofs |
| `outputs/` | outputs of `run_checks.sh` |
| `log.md` | work log |

## Reproduce

Lean 4.36.0 and Mathlib v4.36.0, with [elan](https://github.com/leanprover/elan) installed:

    cd lean                # or: cd lean_second
    lake exe cache get
    lake build

`lean/` prints the axioms used by each result: only `propext`, `Classical.choice` and `Quot.sound`.

Numerical checks (Python 3.13, a few seconds):

    pip install -r requirements.txt
    sh run_checks.sh       # writes outputs/

| Program in `checks/` | Statement |
|---|---|
| `check_theorems_1_2.py` | identities behind Theorem 1.1 and Proposition 4.1; the laminate of Theorem 1.2 for n = 2, …, 6 |
| `check_incompressible.py` | Theorem 1.4: M_3 exactly, M_n by optimization, the matrices of Lemma 3.7 |
| `nodet_verify.py` | Proposition 3.9 (8/3, exact) and the unproved numerical value 2.87 mentioned in the introduction |
| `nodet_search.py` | the search that produced `nodet_depth4.npy` (arguments: depth, seed, seconds); not run by `run_checks.sh` |

## AI use and review status

Claude Opus 5.6 found the results and the proofs, wrote the first Lean formalization and the programs, and drafted the paper.
Gemini Neon and GPT-6.2 Sol reviewed the text; several arguments come from Gemini's reviews, among them the main idea of the
proof that M_n is sharp. Gemini Neon Medium wrote the second Lean formalization. The paper has a full statement. The author read
the manuscript and takes responsibility for the content. The Lean proof scripts have not been reviewed by hand. The paper has not
been peer reviewed.

## Licence

Code (`lean/`, `lean_second/`, `checks/`, scripts): Apache-2.0, see [`LICENSE`](LICENSE).
Paper and outputs: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
