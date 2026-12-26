# Work log

The work was done from 23 to 26 December 2026 with Claude Opus 5.6 in Claude Code. Session records are kept.

1. Question: the optimal constant in Korn-type and geometric rigidity estimates. The first result was a lower bound above 2 for n = 3
   from an explicit laminate.
2. Theorem 1.1 with the determinant as null Lagrangian, and a laminate that reaches the constant in the limit (Theorem 1.2).
   Lean proof for C¹ maps and smooth diffeomorphisms.
3. Literature search (arXiv, Crossref, citations of the main references). No identical result was found.
4. Reviews of the text by GPT-6.2 Sol and Gemini Neon. No error in the main theorems was found. Changes: the equality case for n = 2,
   the case n = 2 without a condition on the determinant, a longer proof of the laminate step.
5. Example 8/3 for n = 3 without a condition on the determinant. A numerical search gives about 2.87, which is not proved.
6. Second Lean formalization by Gemini Neon Medium from the text alone. It also audited the first ten Lean files.
7. Test with the statements only: Gemini Neon proved Theorems 1.1 and 1.2 by the same route. It gave the shorter proof of Lemma 2.1 and
   the upper bound M_n for volume-preserving deformations.
8. New proof of Proposition 4.1 with an explicit constant, from an idea of Gemini.
9. Lean proofs of the remaining results, including the statements in Sobolev spaces.
10. Sharpness of M_n. Gemini Neon supplied a proof with the flow of a divergence-free field. Claude replaced the flow by explicit maps,
    computed M_3 and formalized Theorem 1.4. A further review by Gemini found no error.
11. Whether equality for M_n is possible: yes for n ≥ 3, by theorems of Dacorogna and Tanteri and of Müller and Šverák (Remark 3.8).
    These theorems also imply the sharpness of M_n among Lipschitz maps.

Open: the constant for n ≥ 3 without a condition on the determinant, and the constant for free boundaries.
