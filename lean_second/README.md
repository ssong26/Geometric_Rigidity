# Second Lean formalization

Written by Gemini Neon Medium in Google Antigravity from an earlier version of the paper (draft of 25 December 2026), without
access to the code in `lean/`. Lean 4.36.0, Mathlib v4.36.0. Build with `lake exe cache get` and then `lake build`.

It follows the main steps of the paper. So the two formalizations are two checks of one proof and not two independent proofs.

| Paper | Lean |
|---|---|
| Theorem 1.1 for C¹ maps such that u − x has compact support in Ω | `theorem_1_1_c1`, equality for n ≥ 3 `theorem_1_1_c1_eq` |
| Theorem 1.2 | `theorem_1_2` |
| Corollary 1.3 | `corollary_1_3_bounded`, `corollary_1_3_univ` |
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_eq_iff` |
| Lemma 2.2, also for det F = 0 | `lemma_2_2` |
| Lemmas 3.1, 3.2, 3.3 | `lemma_3_1`, `lemma_3_2`, `lemma_3_3` |

Theorem 1.4, the statements in Sobolev spaces, Proposition 3.9 and Proposition 4.1 are not contained in it.

The Lean files are unchanged. `STATEMENTS.md` and `REPORT.md` are Gemini's own notes; only local folder names were removed. They refer
to the earlier version of the paper. `lakefile.toml` and `lake-manifest.json` are those of `lean/`, with the same version of Mathlib.
Claude recompiled the files, checked the axioms and compared the statements with the paper.
