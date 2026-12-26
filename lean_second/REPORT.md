# Formal Verification Report (`rigidity_constant.tex`)

This report summarizes the independent formal verification in **Lean 4 (v4.36.0) + Mathlib** of the main results of `rigidity_constant.tex`, located in `Rigidity/`.

No external Lean code for this paper was consulted or searched; every definition and proof was built independently from `rigidity_constant.tex` and Mathlib.

---

## 1. Status of Goals

| Goal | Target | Status | File & Theorem(s) |
|---|---|---|---|
| **A** | Lemma 2.1 (all $n \ge 2$) | **Verified** | `Rigidity/Lemma2_1.lean`: `Rigidity.lemma_2_1` |
| **A** | Lemma 2.2 (all $n \ge 2$) | **Verified** | `Rigidity/Lemma2_2.lean`: `Rigidity.lemma_2_2` |
| **B** | Theorem 1.1 ($C^1$, $u - x$ compactly supported in $\Omega$, $\det \nabla u \ge 0$, all $n \ge 2$) | **Verified** | `Rigidity/Theorem1_1.lean`: `Rigidity.theorem_1_1_c1` (via `Rigidity/NullLagrangian.lean`) |
| **C** | Lemma 3.1 (Rank-one laminate step) | **Verified** | `Rigidity/Lemma3_1.lean`: `Rigidity.lemma_3_1` |
| **C** | Lemma 3.2 (Iterated laminate realization) | **Verified** | `Rigidity/Lemma3_2.lean`: `Rigidity.lemma_3_2` |
| **C** | Lemma 3.3 (Leaf matrix estimates & laminate construction) | **Verified** | `Rigidity/Lemma3_3.lean`: `Rigidity.lemma_3_3`, `Rigidity.exists_rigidity_laminate` |
| **C** | Theorem 1.2 (complete, including global $C^\infty$ diffeomorphism of $\mathbb{R}^n$) | **Verified** | `Rigidity/Theorem1_2.lean`: `Rigidity.global_diffeo_of_det_pos_compact_supp`, `Rigidity.theorem_1_2` |
| **D (opt.)** | Equality case for $n \ge 3$ (Lemma 2.1 + Theorem 1.1 $C^1$) | **Verified** | `Rigidity/Lemma2_1.lean`: `Rigidity.lemma_2_1_eq_iff`; `Rigidity/Theorem1_1.lean`: `Rigidity.theorem_1_1_c1_eq` |
| **D (opt.)** | Corollary 1.3 (lower bound $C(\Omega) \ge 1 + \sqrt{n-1}$ for bounded open $\Omega$ and $\Omega = \mathbb{R}^n$) | **Verified** | `Rigidity/Theorem1_2.lean`: `Rigidity.corollary_1_3_bounded`, `Rigidity.corollary_1_3_univ` |
| **D (opt.)** | Theorem 1.1 in $W_0^{1,n}(\Omega; \mathbb{R}^n)$ | **Not formalized — Category (3)** | See Section 5 below |

### Rule Compliance Check
- **Distance, norm, integral**: Distance is Frobenius distance to Mathlib's `Matrix.specialOrthogonalGroup (Fin n) ℝ` ($\det R = 1$); norm is Frobenius norm (`frobNormSq`, `frobNorm`); integrals are standard Lebesgue integrals (`MeasureTheory.volume`).
- **No shortcuts**: Zero occurrences of `sorry`, `admit`, `axiom`, or `native_decide` across `Rigidity.lean` and `Rigidity/*.lean` (verified by regex scan across all `.lean` files).
- **Statement fidelity**: All statements were written and checked word-for-word against `rigidity_constant.tex` in `STATEMENTS.md` prior to proving. Only minor notation/representation notes were added to the Changelog of `STATEMENTS.md`.

---

## 2. Full `lake build` Result

Command executed in `Rigidity/`:
```powershell
lake build
```

Result:
- **Exit code**: `0`
- **Summary**: `Build completed successfully (6066 jobs).`
- **Modules built**:
  - `Rigidity.Defs`
  - `Rigidity.Lemma2_1`
  - `Rigidity.Lemma2_2`
  - `Rigidity.NullLagrangian`
  - `Rigidity.Theorem1_1`
  - `Rigidity.Lemma3_1`
  - `Rigidity.Lemma3_2`
  - `Rigidity.Lemma3_3`
  - `Rigidity.Theorem1_2`
  - `Rigidity` (root aggregator)
- Only benign linter/deprecation/module-system warnings remain; zero errors.

---

## 3. `#print axioms` Output for Every Main Theorem

Executed via `lake env lean --stdin` importing `Rigidity`:

```text
'Rigidity.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.lemma_2_1_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.theorem_1_1_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.theorem_1_1_c1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.lemma_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.global_diffeo_of_det_pos_compact_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.corollary_1_3_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rigidity.corollary_1_3_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every main theorem depends exclusively on the three standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 4. Differences from the Paper's Proofs & Statements

No mathematical errors or gaps were found in `rigidity_constant.tex`. Several proofs were streamlined or adapted to fit Mathlib cleanly:

1. **Lemma 2.1 (`Rigidity/Lemma2_1.lean`)**:
   - *Paper*: Uses coercivity, compactness, first-order optimality ($\partial_i h = 0$), and second-order Taylor variation along $v_i - v_j$ to rule out two distinct positive components.
   - *Lean*: Avoids calculus completely. Uses an exact algebraic two-coordinate identity (`hScalar_update_two`): moving $(v_i, v_j) \mapsto (x, y)$ at constant sum $x + y = v_i + v_j$ satisfies
     $$h(v') - h(v) = \frac{q - P_{ij}}{2}\bigl((x - y)^2 - (v_i - v_j)^2\bigr),$$
     where $P_{ij} = \prod_{k \neq i, j} v_k$. Combined with compactness on $[0, R]^n$ (`IsCompact.exists_isMinOn`), this immediately characterizes any minimizer without partial derivatives; the single-parameter reductions then follow by elementary algebra and Bernoulli's inequality (`one_add_mul_le_pow`).

2. **Lemma 2.2 (`Rigidity/Lemma2_2.lean`)**:
   - *Paper*: Invokes the polar decomposition $F = R U$ with $R \in \mathrm{SO}(n)$ and $U$ symmetric positive semidefinite, and uses the identity $\operatorname{dist}^2(F, \mathrm{SO}(n)) = \sum (v_i - 1)^2$ for $\det F \ge 0$.
   - *Lean*: Proves real singular value decomposition (`exists_svd`) directly from Mathlib's `Matrix.IsHermitian.spectral_theorem` applied to $F^T F$ together with orthonormal basis extension (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), flipping the sign of one zero-singular-value column when $\det(U V^T) = -1$ and $\det F = 0$, to obtain $F = U \operatorname{diag}(v) V^T$ with $U, V \in \mathrm{O}(n)$ and $\det(U V^T) = 1$. From this, `distSOSq_eq_of_det_nonneg` proves $\operatorname{dist}^2(F, \mathrm{SO}(n)) = \sum (v_i - 1)^2$ via Cauchy–Schwarz on $\operatorname{tr}(R^T F) \le \sum v_i$.

3. **Theorem 1.1 — Null-Lagrangian identity & $C^1$ case (`Rigidity/NullLagrangian.lean`, `Rigidity/Theorem1_1.lean`)**:
   - *Paper*: Cites the standard null-Lagrangian identity $\int_\Omega (\det \nabla u - 1)\,dx = 0$ for $u \in x + W_0^{1,n}(\Omega; \mathbb{R}^n)$ (and $C_c^1$).
   - *Lean*: Proves $\int_{\mathbb{R}^n} (\det \nabla u - 1)\,dx = 0$ from scratch:
     - First for $C^2$ compactly supported perturbations (`integral_det_jac_sub_one_eq_zero_of_contDiff2`) via integration by parts in each coordinate (`integral_pderiv_eq_zero`), the cofactor-divergence cancellation using the permutation involution $\sigma \mapsto \sigma \circ (0\; k)$, and symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`).
     - Then for $C^1$ compactly supported perturbations (`integral_det_jac_sub_one_eq_zero`) via convolution mollification with `ContDiffBump` and Lebesgue's Dominated Convergence Theorem.
   - *Statement strengthening*: `theorem_1_1_c1` and `theorem_1_1_c1_eq` do not require `Bornology.IsBounded Ω`, since $u - \mathrm{id}$ has compact support inside $\Omega$.
   - *Equality case ($n \ge 3$)*: For $C^1$ maps, `theorem_1_1_c1_eq` uses continuity of $\det \nabla u$ together with connectedness of $\mathbb{R}^n$: from `lemma_2_1_eq_iff`, $\det \nabla u(x) \in \{0, 1\}$ everywhere, and $\det \nabla u(x) = 1$ outside the compact support, so $\det \nabla u \equiv 1$ everywhere, hence all singular values are $1$, hence $\nabla u(x) \in \mathrm{SO}(n)$ everywhere, and $\int |\nabla u - I|^2 = 0$ forces $\nabla u \equiv I$ and $u(x) = x$.

4. **Lemma 3.1 (`Rigidity/Lemma3_1.lean`)**:
   - *Paper*: Takes an arbitrary $W \Subset U$, scales a 1-periodic smooth profile by $1/k$, and passes to the limit $k \to \infty$ using periodic averaging.
   - *Lean*: Orthogonally aligns $m$ with $e_0$ (`exists_orth_align`), approximates the rotated open set $e_Q(U)$ from inside by a finite disjoint union of dyadic open cubes (`exists_dyadic_cubes_inner`), constructs a smooth cutoff $\chi \in C_c^\infty(e_Q(U))$ equal to $1$ on the slightly shrunk cubes (`exists_smooth_cutoff`), and reduces the measure lower bounds $|U_P| \ge \lambda |U| - \eta$ and $|U_Q| \ge (1-\lambda)|U| - \eta$ to elementary 1D periodic interval counting (`volume_periodic_Ioo_ge`).

5. **Theorem 1.2 — Global $C^\infty$ diffeomorphism (`Rigidity/Theorem1_2.lean`)**:
   - *Paper*: Cites Hadamard's global inversion theorem / covering space theory (local diffeomorphism + properness + simple connectedness of $\mathbb{R}^n$).
   - *Lean*: Proves `global_diffeo_of_det_pos_compact_supp` directly without algebraic topology:
     1. Local $C^\infty$ inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph` and `to_localInverse`) at every $x \in \mathbb{R}^n$.
     2. Properness / closed map property from $u(x) = x$ outside a compact ball $B(0, R)$.
     3. Finiteness of every fiber $u^{-1}(y)$ (closed discrete subset of a compact ball).
     4. Local constancy of the fiber cardinality $y \mapsto |u^{-1}(y)|$ via disjoint local-diffeomorphism neighborhoods around each point of $u^{-1}(y)$.
     5. Connectedness of $\mathbb{R}^n$ (`isPreconnected_univ`) implies $|u^{-1}(y)|$ is globally constant.
     6. Evaluating at $y_0$ with $\|y_0\| > \max(R, \sup_{\overline{B}(0, R)} \|u\|)$ gives $u^{-1}(y_0) = \{y_0\}$, so $|u^{-1}(y)| = 1$ for all $y \in \mathbb{R}^n$, yielding a global bijection whose inverse is locally (hence globally) $C^\infty$.

6. **Corollary 1.3 (`Rigidity/Theorem1_2.lean`)**:
   - Split into `corollary_1_3_bounded` (using Bochner set integrals on bounded open $\Omega$) and `corollary_1_3_univ` (using `ENNReal` Lebesgue integrals `∫⁻` on $\mathbb{R}^n$, because Mathlib's Bochner integral assigns `0` to non-integrable functions, whereas the paper uses $\int_{\mathbb{R}^n} |\nabla u - R|^2 \,dx = +\infty$ for $R \neq I$).

---

## 5. Unfinished Optional Goal: $W_0^{1,n}$ Case of Theorem 1.1

- **Classification**: **Category (3)** — *The paper's proof is correct; Mathlib currently lacks the required Sobolev space infrastructure.*
- **What is missing in Mathlib (v4.36.0)**:
  - Weak derivatives and Sobolev spaces $W^{1,p}(\Omega; \mathbb{R}^n)$ and $W_0^{1,p}(\Omega; \mathbb{R}^n)$ (defined as the $W^{1,p}$-closure of $C_c^\infty(\Omega; \mathbb{R}^n)$).
  - Continuity of the determinant functional $u \mapsto \int_\Omega (\det \nabla u - 1)\,dx$ with respect to the $W^{1,n}$ norm (used to extend the null-Lagrangian identity from $C_c^\infty$ to $x + W_0^{1,n}$).
  - Note: Once $W_0^{1,n}$ is defined as the $W^{1,n}$-closure of $C_c^\infty$, the upper bound inequality itself is a direct consequence of our already-verified `lemma_2_2`, `lemma_2_1`, and `integral_det_jac_sub_one_eq_zero` plus Hölder's inequality for the $n$-linear map $\det$.

---

## 6. Difficulties Encountered and Resolutions

1. **Mathlib v4.36.0 API and `ContDiff` universe level**:
   - In Mathlib v4.36.0, $C^\infty$ is `ContDiff ℝ (⊤ : ℕ∞)` (distinct from `⊤ : WithTop ℕ∞`, which denotes real-analytic `ω`). Keeping all smoothness statements consistently at `(⊤ : ℕ∞)` resolved `ContDiff` coercion mismatches across `NullLagrangian.lean`, `Lemma3_1.lean`, and `Theorem1_2.lean`.
2. **Real SVD and $\mathrm{SO}(n)$ vs $\mathrm{O}(n)$**:
   - Mathlib provides spectral decomposition for Hermitian matrices (`Matrix.IsHermitian.spectral_theorem`) rather than a packaged real SVD with $\det(UV^T) = 1$. Constructing the orthogonal complement for the kernel of $F$ via `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` and flipping one sign when $\det(UV^T) = -1$ cleanly bridged $\mathrm{O}(n)$ to $\mathrm{SO}(n)$.
3. **Null-Lagrangian identity for $C^1$ maps**:
   - Proving $\int (\det \nabla u - 1) = 0$ for $C^1_c$ (not just $C^2_c$) required setting up a clean `ContDiffBump` convolution mollification pipeline in `NullLagrangian.lean`, proving uniform bounds on the mollified Jacobians, and passing to the limit via Dominated Convergence.
4. **Finite-sum / list indexing and elaborator performance in `Theorem1_2.lean`**:
   - Rewriting `∑ i : Fin L.length, ...` into `(L.map ...).sum` required a small inductive lemma `sum_fin_list_get` to avoid `List.ofFn` unfolding issues on `cons` lists.
   - Avoiding metavariables in `setLIntegral_mono'` and using `setLIntegral_le_lintegral` resolved a `whnf` heartbeat timeout in `corollary_1_3_univ`.
   - Handling arbitrary (possibly negative) $C < K_n$ in `corollary_1_3_univ` cleanly used `C' = max C 0 < KConst n` when invoking `theorem_1_2`.
