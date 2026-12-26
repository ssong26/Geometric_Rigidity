# Formalized Definitions and Theorem Statements (`STATEMENTS.md`)

This document records all core definitions and theorem statements to be formalized in Lean 4 (v4.36.0) + Mathlib, checked word-for-word against `rigidity_constant.tex`.

---

## 1. Core Definitions

| Paper notation | Lean identifier | Exact definition | Notes / Faithfulness |
|---|---|---|---|
| $\mathbb{R}^n$ | `Fin n → ℝ` | Standard $n$-tuple of reals with product Lebesgue measure `MeasureTheory.volume` | Standard Lebesgue measure on $\mathbb{R}^n$. |
| $q := \sqrt{n-1}$ | `qConst n` | `Real.sqrt ((n : ℝ) - 1)` | For $n \ge 2$, $q \ge 1$ and $n = q^2 + 1$. |
| $K_n := 1 + \sqrt{n-1}$ | `KConst n` | `1 + qConst n` | Exact match. |
| $\|a\|$ (Euclidean vector norm) | `euclidNorm a` | `Real.sqrt (∑ i : Fin n, (a i) ^ 2)` | Exact Euclidean norm on $\mathbb{R}^n$ (distinct from the sup norm on `Fin n → ℝ`). |
| $\|A\|^2$ (Frobenius norm squared) | `frobNormSq A` | `∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2` | Explicit Frobenius norm squared. |
| $\|A\|$ (Frobenius norm) | `frobNorm A` | `Real.sqrt (frobNormSq A)` | Agrees with Mathlib's `Matrix.frobeniusNormedAddCommGroup`. |
| $\mathrm{SO}(n)$ | `Matrix.specialOrthogonalGroup (Fin n) ℝ` | `{ R : Matrix (Fin n) (Fin n) ℝ // R * Rᵀ = 1 ∧ R.det = 1 }` | Mathlib's standard `SO(n)` with $\det R = 1$. |
| $\operatorname{dist}(F, \mathrm{SO}(n))$ | `distSO F` | `sInf { d : ℝ \| ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, d = frobNorm (F - R.1) }` | Frobenius distance to $\mathrm{SO}(n)$ ($\det = 1$). |
| $\operatorname{dist}^2(F, \mathrm{SO}(n))$ | `distSOSq F` | `(distSO F) ^ 2` | Equals `sInf { d \| ∃ R ∈ SO(n), d = frobNormSq (F - R) }`. |
| $\nabla u(x)$ | `jac u x` | `LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap` | Entry $(i,j)$ is $\partial_j u_i(x)$; $\nabla(Fx) = F$, $\nabla(x) = I$, $\nabla(\psi(x)a) = a \otimes \nabla \psi(x)$. |
| $a \otimes m$ | `Matrix.vecMulVec a m` | `(a ⊗ m) i j = a i * m j` | Matches Section 3.3 row convention: row $i$ of $a \otimes m$ is $a_i m$. |
| $v_1, \dots, v_n$ (singular values of $F$) | `singularValues F` | `fun i => Real.sqrt ((Matrix.isHermitian_transpose_mul_self F).eigenvalues i)` | Square roots of eigenvalues of $F^T F$. |
| $h(v)$ (Eq. 2.1) | `hScalar v` | `qConst n * (∑ i, (v i) ^ 2) - 2 * (1 + qConst n) * (∑ i, v i) + 2 * (∏ i, v i) + qConst n * (1 + qConst n) ^ 2` | Word-for-word match with Eq. (2.1). |
| $\int_\Omega f \,dx$ | `∫ x in Ω, f x` | `MeasureTheory.setIntegral volume Ω f` | Standard Lebesgue integral on $\Omega \subset \mathbb{R}^n$. |

---

## 2. Goal A: Lemma 2.1 and Lemma 2.2 (all $n \ge 2$)

### Lemma 2.1 (Paper: Lemma `scalar`)
**Paper statement:**
> For all $v = (v_1, \dots, v_n) \in [0, \infty)^n$,
> $$h(v) := q \sum_{i=1}^n v_i^2 - 2(1+q)\sum_{i=1}^n v_i + 2\prod_{i=1}^n v_i + q(1+q)^2 \ge 0.$$
> For $n \ge 3$, equality holds exactly if $v = (1, \dots, 1)$ or if $v$ is a permutation of $(s, \dots, s, 0)$ with $s = 1 + 1/q$.

**Lean statements:**
```lean
theorem lemma_2_1 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ hScalar v

theorem lemma_2_1_eq_iff {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    hScalar v = 0 ↔
      (∀ i, v i = 1) ∨
      (∃ i₀ : Fin n, v i₀ = 0 ∧ ∀ i ≠ i₀, v i = 1 + 1 / qConst n)
```

### Lemma 2.2 (Paper: Lemma `pointwise`)
**Paper statement:**
> Let $F \in \mathbb{R}^{n \times n}$ with $\det F \ge 0$ have singular values $v_1, \dots, v_n$. Then
> $$K_n \operatorname{dist}^2(F, \mathrm{SO}(n)) - |F - I|^2 = h(v) + 2\bigl[\operatorname{tr}(F - I) - (\det F - 1)\bigr].$$

**Lean statement:**
```lean
theorem lemma_2_2 {n : ℕ} (hn : 2 ≤ n) (F : Matrix (Fin n) (Fin n) ℝ) (hdet : 0 ≤ F.det) :
    KConst n * distSOSq F - frobNormSq (F - 1) =
      hScalar (singularValues F) + 2 * ((F - 1).trace - (F.det - 1))
```

---

## 3. Goal B: Theorem 1.1 ($C^1$, compactly supported $u - x$ in $\Omega$, $\det \nabla u \ge 0$)

**Paper statement (Theorem `upper`, restricted to $C^1$ with $u - x$ compactly supported in $\Omega$):**
> Let $n \ge 2$, let $\Omega \subset \mathbb{R}^n$ be a bounded open set, and let $u$ be $C^1$ with $u - x$ compactly supported in $\Omega$ and $\det \nabla u \ge 0$. Then
> $$\int_\Omega |\nabla u - I|^2 \,dx \le K_n \int_\Omega \operatorname{dist}^2(\nabla u, \mathrm{SO}(n)) \,dx.$$

**Lean statement:**
```lean
theorem theorem_1_1_c1 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (u : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hsub : tsupport (fun x => u x - x) ⊆ Ω)
    (hdet : ∀ x ∈ Ω, 0 ≤ (jac u x).det) :
    ∫ x in Ω, frobNormSq (jac u x - 1) ≤
      KConst n * ∫ x in Ω, distSOSq (jac u x)
```
*(Note: Omitting `Bornology.IsBounded Ω` is strictly stronger, since `u - id` has compact support inside `Ω`, so both integrands vanish outside a compact subset of `Ω`. Every bounded open `Ω` is covered as a special case.)*

---

## 4. Goal C: Theorem 1.2 (complete, including Lemmas 3.1, 3.2, 3.3 and $C^\infty$ diffeomorphism)

### Lemma 3.1 (Paper: Lemma `step`)
**Paper statement:**
> Let $F \in \mathbb{R}^{n \times n}$, $a, m \in \mathbb{R}^n \setminus \{0\}$ and $0 < \lambda < 1$, and suppose that $P = F + (1-\lambda)a \otimes m$, $Q = F - \lambda a \otimes m$ have positive determinants. Let $U \subset \mathbb{R}^n$ be a bounded open set and $\eta > 0$. There are $\varphi \in C_c^\infty(U; \mathbb{R}^n)$ and disjoint open sets $U_P, U_Q \subset U$ such that $F + \nabla \varphi = P$ on $U_P$ and $F + \nabla \varphi = Q$ on $U_Q$, and moreover
> $$|U_P| \ge \lambda |U| - \eta, \quad |U_Q| \ge (1-\lambda)|U| - \eta, \quad |\nabla \varphi| \le |a||m| + 1, \quad \det(F + \nabla \varphi) > 0 \text{ in } U.$$

**Lean statement:**
```lean
theorem lemma_3_1 {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (a m : Fin n → ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hP : 0 < (F + (1 - lam) • Matrix.vecMulVec a m).det)
    (hQ : 0 < (F - lam • Matrix.vecMulVec a m).det)
    (U : Set (Fin n → ℝ)) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (η : ℝ) (hη : 0 < η) :
    ∃ (φ : (Fin n → ℝ) → (Fin n → ℝ)) (U_P U_Q : Set (Fin n → ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧
      IsOpen U_P ∧ IsOpen U_Q ∧
      U_P ⊆ U ∧ U_Q ⊆ U ∧
      Disjoint U_P U_Q ∧
      (∀ x ∈ U_P, F + jac φ x = F + (1 - lam) • Matrix.vecMulVec a m) ∧
      (∀ x ∈ U_Q, F + jac φ x = F - lam • Matrix.vecMulVec a m) ∧
      lam * (volume U).toReal - η ≤ (volume U_P).toReal ∧
      (1 - lam) * (volume U).toReal - η ≤ (volume U_Q).toReal ∧
      (∀ x, frobNorm (jac φ x) ≤ euclidNorm a * euclidNorm m + 1) ∧
      (∀ x ∈ U, 0 < (F + jac φ x).det)
```

### Finite Laminate and Lemma 3.2 (Paper: Lemma `iter`)
**Lean definition:**
```lean
inductive PosDetLaminate (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ → List (ℝ × Matrix (Fin n) (Fin n) ℝ) → Prop
  | single (F : Matrix (Fin n) (Fin n) ℝ) (hF : 0 < F.det) :
      PosDetLaminate n F [(1, F)]
  | split {F : Matrix (Fin n) (Fin n) ℝ}
      {pre post : List (ℝ × Matrix (Fin n) (Fin n) ℝ)}
      {w : ℝ} {Fj : Matrix (Fin n) (Fin n) ℝ}
      (hl : PosDetLaminate n F (pre ++ (w, Fj) :: post))
      (a m : Fin n → ℝ) (ha : a ≠ 0) (hm : m ≠ 0)
      (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
      (hP : 0 < (Fj + (1 - lam) • Matrix.vecMulVec a m).det)
      (hQ : 0 < (Fj - lam • Matrix.vecMulVec a m).det) :
      PosDetLaminate n F
        (pre ++ (lam * w, Fj + (1 - lam) • Matrix.vecMulVec a m) ::
                ((1 - lam) * w, Fj - lam • Matrix.vecMulVec a m) :: post)
```

**Lean statement:**
```lean
theorem lemma_3_2 {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {L : List (ℝ × Matrix (Fin n) (Fin n) ℝ)}
    (hL : PosDetLaminate n F L) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (U : Set (Fin n → ℝ)), IsOpen U → Bornology.IsBounded U →
      ∀ η > 0,
        ∃ (φ : (Fin n → ℝ) → (Fin n → ℝ)) (Us : Fin L.length → Set (Fin n → ℝ)),
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧
          tsupport φ ⊆ U ∧
          (∀ i, IsOpen (Us i)) ∧
          (∀ i, Us i ⊆ U) ∧
          Pairwise (Disjoint on Us) ∧
          (∀ i, ∀ x ∈ Us i, F + jac φ x = (L.get i).2) ∧
          (∀ i, (L.get i).1 * (volume U).toReal - η ≤ (volume (Us i)).toReal) ∧
          (∀ x, frobNorm (jac φ x) ≤ M) ∧
          (∀ x ∈ U, 0 < (F + jac φ x).det)
```

### Lemma 3.3 (Paper: Lemma `leaves`)
**Paper statement:**
> For $i = 1, \dots, N$,
> $$|F_i - I|^2 = 2(1+q) - 2\delta + \delta^2, \qquad \operatorname{dist}^2(F_i, \mathrm{SO}(n)) \le 1 + (1+\delta)^2.$$

**Lean statement:**
For any leaf matrix $F$ produced by the $n-2$ splitting rounds starting from $A = I + v \otimes e_n$ (having $\operatorname{tr} F = n - 1 + \delta$, last row $\delta e_n$, and first $n-1$ rows mutually orthogonal of Euclidean length $s = 1 + 1/q$):
```lean
theorem lemma_3_3 {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (F : Matrix (Fin n) (Fin n) ℝ)
    (hF_tr : F.trace = (n : ℝ) - 1 + δ)
    (hF_last : F ⟨n - 1, by omega⟩ = δ • Pi.single ⟨n - 1, by omega⟩ 1)
    (hF_orth : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → i ≠ j →
      dotProduct (F i) (F j) = 0)
    (hF_len : ∀ i : Fin n, i.val < n - 1 →
      dotProduct (F i) (F i) = (1 + 1 / qConst n) ^ 2) :
    frobNormSq (F - 1) = 2 * (1 + qConst n) - 2 * δ + δ ^ 2 ∧
    distSOSq F ≤ 1 + (1 + δ) ^ 2
```

### Theorem 1.2 (Paper: Theorem `lower`)
**Paper statement:**
> Let $n \ge 2$, let $\Omega \subset \mathbb{R}^n$ be open and nonempty, and let $\kappa < K_n$. There is a $C^\infty$ diffeomorphism $u$ of $\mathbb{R}^n$ onto itself with $\det \nabla u > 0$ everywhere and $u(x) = x$ outside a compact subset of $\Omega$, such that
> $$\int_\Omega |\nabla u - I|^2 \,dx > \kappa \int_\Omega \operatorname{dist}^2(\nabla u, \mathrm{SO}(n)) \,dx.$$

**Lean statement:**
```lean
theorem theorem_1_2 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {κ : ℝ} (hκ : κ < KConst n) :
    ∃ u : (Fin n → ℝ) ≃ (Fin n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      ContDiff ℝ (⊤ : ℕ∞) u.symm ∧
      (∀ x, 0 < (jac u x).det) ∧
      HasCompactSupport (fun x => u x - x) ∧
      tsupport (fun x => u x - x) ⊆ Ω ∧
      κ * ∫ x in Ω, distSOSq (jac u x) < ∫ x in Ω, frobNormSq (jac u x - 1)
```

---

## 5. Goal D (Optional): Equality Case ($n \ge 3$), Corollary 1.3, and $W^{1,n}_0$

### Equality Case of Theorem 1.1 ($C^1$, $n \ge 3$)
```lean
theorem theorem_1_1_c1_eq {n : ℕ} (hn : 3 ≤ n) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (u : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hsub : tsupport (fun x => u x - x) ⊆ Ω)
    (hdet : ∀ x ∈ Ω, 0 ≤ (jac u x).det)
    (heq : ∫ x in Ω, frobNormSq (jac u x - 1) =
      KConst n * ∫ x in Ω, distSOSq (jac u x)) :
    ∀ x, u x = x
```

### Corollary 1.3 (Lower bound on $C(\Omega)$ and $C(\mathbb{R}^n)$)
For any open nonempty $\Omega \subset \mathbb{R}^n$ (in particular bounded Lipschitz domains or $\Omega = \mathbb{R}^n$), if a constant $C$ satisfies
$$\forall u \in C^\infty\text{-diffeo}(\mathbb{R}^n) \text{ with } u(x) = x \text{ outside compact } \subset \Omega,\quad \inf_{R \in \mathrm{SO}(n)} \int_\Omega |\nabla u - R|^2 \,dx \le C \int_\Omega \operatorname{dist}^2(\nabla u, \mathrm{SO}(n)) \,dx,$$
then $C \ge K_n = 1 + \sqrt{n-1}$. (For bounded $\Omega$, $\int_\Omega \nabla u = |\Omega| I$ implies $\inf_{R \in \mathrm{SO}(n)} \int_\Omega |\nabla u - R|^2 \,dx = \int_\Omega |\nabla u - I|^2 \,dx$; for $\Omega = \mathbb{R}^n$, $\int_{\mathbb{R}^n} |\nabla u - R|^2 \,dx = +\infty$ for $R \neq I$.)

---

## Changelog of Statement Modifications

1. **`lemma_3_2` (`Rigidity/Lemma3_2.lean`)**: Wrote `Pairwise (Function.onFun Disjoint Us)` instead of `Pairwise (Disjoint on Us)`. Reason: pure notation expansion (`on` is scoped infix notation for `Function.onFun`); mathematically and definitionally identical.
2. **`corollary_1_3_bounded` and `corollary_1_3_univ` (`Rigidity/Theorem1_2.lean`)**: Formalized the two cases of Corollary 1.3 separately so that the whole-space case (`Ω = ℝ^n`) uses `ENNReal` Lebesgue integrals (`∫⁻ x, ENNReal.ofReal (...)`) to faithfully capture $\int_{\mathbb{R}^n} |\nabla u - R|^2 \,dx = +\infty$ for $R \neq I$ (whereas Mathlib's Bochner integral `∫` maps non-integrable functions to `0`). Both signatures match Section 5 above:
   - `corollary_1_3_bounded`: bounded nonempty open `Ω ⊆ ℝ^n`, Bochner set integrals on `Ω`.
   - `corollary_1_3_univ`: `Ω = ℝ^n`, `ENNReal` Lebesgue integrals `∫⁻`.
3. **All other theorem statements** (`lemma_2_1`, `lemma_2_1_eq_iff`, `lemma_2_2`, `theorem_1_1_c1`, `theorem_1_1_c1_eq`, `lemma_3_1`, `lemma_3_3`, `theorem_1_2`): **unchanged** from the initial word-for-word specification above.
