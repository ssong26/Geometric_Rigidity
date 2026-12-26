import Rigidity.Lemma3_2

open scoped Matrix BigOperators RealInnerProductSpace

namespace Rigidity

/-! ### Explicit laminate construction (Section 3.3) -/

/-- `s = 1 + 1 / q`. -/
noncomputable def sConst (n : ℕ) : ℝ := 1 + 1 / qConst n

/-- `α = √(s² - 1)`. -/
noncomputable def alphaConst (n : ℕ) : ℝ := Real.sqrt ((sConst n) ^ 2 - 1)

lemma sConst_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < sConst n := by
  unfold sConst
  have hq : 0 < qConst n := qConst_pos hn
  linarith [div_pos zero_lt_one hq]

lemma alphaConst_sq {n : ℕ} (hn : 2 ≤ n) : (alphaConst n) ^ 2 = (sConst n) ^ 2 - 1 := by
  unfold alphaConst
  have hs : 1 < sConst n := sConst_gt_one hn
  exact Real.sq_sqrt (by nlinarith)

lemma alphaConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < alphaConst n := by
  unfold alphaConst
  have hs : 1 < sConst n := sConst_gt_one hn
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- **Lemma 3.3** (Paper: Lemma `leaves`): For any leaf matrix `F` with `tr F = n - 1 + δ`,
last row `δ e_n`, and first `n - 1` rows mutually orthogonal of length `s = 1 + 1/q`,
`|F - I|² = 2(1 + q) - 2δ + δ²` and `dist²(F, SO(n)) ≤ 1 + (1 + δ)²`. -/
theorem lemma_3_3 {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (F : Matrix (Fin n) (Fin n) ℝ)
    (hF_tr : F.trace = (n : ℝ) - 1 + δ)
    (hF_last : F ⟨n - 1, by omega⟩ = δ • Pi.single ⟨n - 1, by omega⟩ 1)
    (hF_orth : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → i ≠ j →
      dotProduct (F i) (F j) = 0)
    (hF_len : ∀ i : Fin n, i.val < n - 1 →
      dotProduct (F i) (F i) = (1 + 1 / qConst n) ^ 2) :
    frobNormSq (F - 1) = 2 * (1 + qConst n) - 2 * δ + δ ^ 2 ∧
    distSOSq F ≤ 1 + (1 + δ) ^ 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hq_pos : 0 < qConst n := qConst_pos hn
  have hq_ne : qConst n ≠ 0 := ne_of_gt hq_pos
  have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
  have hs_pos : 0 < sConst n := lt_trans zero_lt_one (sConst_gt_one hn)
  have hcard_erase : ((Finset.univ.erase last).card : ℝ) = (qConst n) ^ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hq2]
  -- Part 1: |F - I|² = 2(1 + q) - 2δ + δ²
  have hpart1 : frobNormSq (F - 1) = 2 * (1 + qConst n) - 2 * δ + δ ^ 2 := by
    have hF_sq : frobNormSq F = (1 + qConst n) ^ 2 + δ ^ 2 := by
      unfold frobNormSq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hlast_sq : ∑ j : Fin n, (F last j) ^ 2 = δ ^ 2 := by
        have hFlast_j : ∀ j : Fin n, F last j = if j = last then δ else 0 := fun j => by
          have h := congrFun hF_last j
          simpa [Pi.smul_apply, Pi.single_apply, smul_eq_mul] using h
        simp_rw [hFlast_j]
        rw [Finset.sum_eq_single last]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ last) h
      have hrest_sq : ∑ i ∈ Finset.univ.erase last, ∑ j : Fin n, (F i j) ^ 2 = (1 + qConst n) ^ 2 := by
        have hrow : ∀ i ∈ Finset.univ.erase last, ∑ j : Fin n, (F i j) ^ 2 = (1 + 1 / qConst n) ^ 2 := by
          intro i hi
          have hilt : i.val < n - 1 := by
            have hne : i ≠ last := (Finset.mem_erase.mp hi).1
            have : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
            omega
          simpa [dotProduct, sq] using hF_len i hilt
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        field_simp [hq_ne]
        ring
      rw [hlast_sq, hrest_sq]
      ring
    rw [frobNormSq_sub_one, hF_sq, hF_tr]
    nlinarith
  -- Part 2: dist²(F, SO(n)) ≤ 1 + (1 + δ)²
  have hpart2 : distSOSq F ≤ 1 + (1 + δ) ^ 2 := by
    -- Build orthonormal family from first n-1 rows divided by s
    let s : Set (Fin n) := { i | i ≠ last }
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 ((sConst n)⁻¹ • F i)
    have hw_orth : Orthonormal ℝ (s.domRestrict w) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hilt : i.val < n - 1 := by
        have : i.val ≠ n - 1 := fun h => hi (Fin.ext h); omega
      have hjlt : j.val < n - 1 := by
        have : j.val ≠ n - 1 := fun h => hj (Fin.ext h); omega
      change inner ℝ (w i) (w j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
      have hinner : inner ℝ (w i) (w j) = (sConst n)⁻¹ * (sConst n)⁻¹ * dotProduct (F i) (F j) := by
        simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.smul_apply,
          smul_eq_mul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_; ring
      rw [hinner]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [hF_len i hilt]
        change (sConst n)⁻¹ * (sConst n)⁻¹ * (sConst n) ^ 2 = 1
        field_simp [ne_of_gt hs_pos]
      · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
        rw [hF_orth i j hilt hjlt hij]
        simp [hne]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp [finrank_euclideanSpace]
    obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hcard
    -- Let R₀ have rows b i; adjust sign of last row so det R = 1
    let R0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i c => (b i) c
    have hR0_orth : R0 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      have hinner := (orthonormal_iff_ite.mp b.orthonormal) i j
      have hdot : (R0 * R0ᵀ) i j = inner ℝ (b i) (b j) := by
        simp only [R0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hdot, hinner, Matrix.one_apply]
    have hR0_det_sq : R0.det ^ 2 = 1 := by
      have h1 : (R0 * R0ᵀ).det = 1 := by
        have hmul : R0 * R0ᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.mem_unitaryGroup_iff.mp hR0_orth
        rw [hmul, Matrix.det_one]
      rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    let ε : ℝ := if R0.det = 1 then 1 else -1
    have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => if i = last then ε else 1
    let R : Matrix (Fin n) (Fin n) ℝ := J * R0
    have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [J, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp [← sq, hε_sq]
      · simp [hij]
    have hJ_det : J.det = ε := by
      rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
      simp only [↓reduceIte]
      have h1 : ∏ i ∈ Finset.univ.erase last, (if i = last then ε else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [h1, mul_one]
    have hR_SO : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨(Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hJ_orth hR0_orth, ?_⟩
      rw [Matrix.det_mul, hJ_det]
      rcases sq_eq_one_iff.mp hR0_det_sq with h1 | hm1
      · simp [ε, h1]
      · norm_num [ε, hm1]
    have hle := distSOSq_le_frobNormSq F ⟨R, hR_SO⟩
    refine le_trans hle ?_
    unfold frobNormSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    -- First n-1 rows contribute (n - 1) * (s - 1)^2 = 1
    have hrest : ∑ i ∈ Finset.univ.erase last, ∑ j : Fin n, ((F - R) i j) ^ 2 = 1 := by
      have hrow : ∀ i ∈ Finset.univ.erase last, ∑ j : Fin n, ((F - R) i j) ^ 2 = (1 / qConst n) ^ 2 := by
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hne (Fin.ext h); omega
        have hRi : ∀ j, R i j = (sConst n)⁻¹ * F i j := by
          intro j
          simp only [R, J, Matrix.diagonal_mul, hne, ↓reduceIte, one_mul, R0, Matrix.of_apply,
            hb i hne, w, Pi.smul_apply, smul_eq_mul]
        have hsub : ∀ j, (F - R) i j = (1 - (sConst n)⁻¹) * F i j := fun j => by
          simp only [Matrix.sub_apply, hRi j]; ring
        simp_rw [hsub, mul_pow, ← Finset.mul_sum]
        have hsum_F : ∑ j : Fin n, (F i j) ^ 2 = (sConst n) ^ 2 := by
          unfold sConst; simpa [dotProduct, sq] using hF_len i hilt
        rw [hsum_F]
        have h1 : (1 - (sConst n)⁻¹) * sConst n = 1 / qConst n := by
          have hs_ne : sConst n ≠ 0 := ne_of_gt hs_pos
          field_simp [hs_ne]
          unfold sConst
          field_simp [hq_ne]
          ring
        calc (1 - (sConst n)⁻¹) ^ 2 * (sConst n) ^ 2
            = ((1 - (sConst n)⁻¹) * sConst n) ^ 2 := by ring
          _ = (1 / qConst n) ^ 2 := by rw [h1]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      field_simp [hq_ne]
    -- Last row contributes ≤ (1 + δ)^2
    have hlast : ∑ j : Fin n, ((F - R) last j) ^ 2 ≤ (1 + δ) ^ 2 := by
      have hRlast_norm : ∑ j : Fin n, (R last j) ^ 2 = 1 := by
        have h1 : (R * Rᵀ) last last = 1 := by
          have hmul : R * Rᵀ = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR_SO).1
          rw [hmul, Matrix.one_apply_eq]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
      have hRlast_entry : |R last last| ≤ 1 := by
        have hsq : (R last last) ^ 2 ≤ 1 := by
          rw [← hRlast_norm]
          exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ last)
        nlinarith [sq_abs (R last last)]
      have hexp : ∑ j : Fin n, ((F - R) last j) ^ 2 =
          (∑ j : Fin n, (F last j) ^ 2) - 2 * (∑ j : Fin n, F last j * R last j) +
          (∑ j : Fin n, (R last j) ^ 2) := by
        calc ∑ j : Fin n, ((F - R) last j) ^ 2
            = ∑ j : Fin n, ((F last j) ^ 2 - 2 * (F last j * R last j) + (R last j) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
          _ = (∑ j : Fin n, (F last j) ^ 2) - (∑ j : Fin n, 2 * (F last j * R last j)) +
              (∑ j : Fin n, (R last j) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.mul_sum]
      have hFlast_j : ∀ j : Fin n, F last j = if j = last then δ else 0 := fun j => by
        have h := congrFun hF_last j
        simpa [Pi.smul_apply, Pi.single_apply, smul_eq_mul] using h
      have hFlast_sq : ∑ j : Fin n, (F last j) ^ 2 = δ ^ 2 := by
        simp_rw [hFlast_j]
        rw [Finset.sum_eq_single last]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ last) h
      have hdot : ∑ j : Fin n, F last j * R last j = δ * R last last := by
        simp_rw [hFlast_j]
        rw [Finset.sum_eq_single last]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ last) h
      rw [hexp, hFlast_sq, hdot, hRlast_norm]
      have hR_ge : -1 ≤ R last last := (abs_le.mp hRlast_entry).1
      nlinarith
    linarith
  exact ⟨hpart1, hpart2⟩

/-! ### Stage-by-stage construction of the laminate of Section 3.3 -/

/-- Determinant of an upper-triangular `Fin n × Fin n` matrix is the product of its diagonal. -/
private lemma det_upperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, j.val < i.val → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [Matrix.transpose_apply]
  · intro σ _ hσ
    have hex : ∃ i : Fin n, (σ i).val < i.val := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun i => Fin.ext ?_
      have hsum : ∑ k : Fin n, (σ k).val = ∑ k : Fin n, k.val :=
        Fintype.sum_equiv σ (fun k => (σ k).val) (fun k => k.val) (fun _ => rfl)
      have hle : ∀ k ∈ Finset.univ, k.val ≤ (σ k).val := fun k _ => hall k
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i (Finset.mem_univ i)).symm
    obtain ⟨i, hi⟩ := hex
    have hprod0 : ∏ k : Fin n, Mᵀ (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Matrix.transpose_apply] using hM i (σ i) hi)
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Matrix invariant at stage `r` (`1 ≤ r ≤ n - 1`) of the laminate construction. -/
private def IsStageMatrix {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (r : ℕ) (F : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  F.det = δ ∧
  F.trace = (n : ℝ) - 1 + δ ∧
  F ⟨n - 1, by omega⟩ = δ • Pi.single ⟨n - 1, by omega⟩ 1 ∧
  (∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → i ≠ j → dotProduct (F i) (F j) = 0) ∧
  (∀ i : Fin n, i.val < r → dotProduct (F i) (F i) = (sConst n) ^ 2) ∧
  (∀ i : Fin n, r ≤ i.val → i.val < n - 1 → F i = Pi.single i 1)

/-- The initial matrix `A = I + v ⊗ e_n` satisfies `IsStageMatrix hn δ 1 A`. -/
private lemma isStageMatrix_A {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} :
    let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
    let en : Fin n → ℝ := Pi.single ⟨n - 1, by omega⟩ 1
    let v : Fin n → ℝ := alphaConst n • e0 - (1 - δ) • en
    IsStageMatrix hn δ 1 (1 + Matrix.vecMulVec v en) := by
  intro e0 en v
  let A : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.vecMulVec v en
  change IsStageMatrix hn δ 1 A
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hrow0 : A ⟨0, by omega⟩ = e0 + alphaConst n • en := by
    ext j
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, v, e0, en,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.add_apply]
    by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj; simp [h0n, h0n.symm]
    · simp [hj, eq_comm]
  have hrow_mid : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 → A i = Pi.single i 1 := by
    intro i hi1 hin
    have hi0 : i ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hin' : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    ext j
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, v, e0, en,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [hi0, hin', eq_comm]
  have hrow_last : A ⟨n - 1, by omega⟩ = δ • en := by
    ext j
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, v, e0, en,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj; simp [h0n.symm]
    · simp [hj, eq_comm]
  -- A is upper triangular with diagonal (1, ..., 1, δ), so det A = δ and tr A = n - 1 + δ
  have htri : ∀ i j : Fin n, j.val < i.val → A i j = 0 := by
    intro i j hij
    have hj_ne_last : j ≠ ⟨n - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hij_ne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [A, Matrix.one_apply_ne hij_ne, Matrix.vecMulVec_apply, en, Pi.single_eq_of_ne hj_ne_last]
  have hdiag : ∀ i : Fin n, A i i = if i = ⟨n - 1, by omega⟩ then δ else 1 := by
    intro i
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi; simp [hrow_last, en]
    · simp only [hi, ↓reduceIte]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [hrow0, e0, en, h0n]
      · have h1 : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega
        have h2 : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hi (Fin.ext h); omega
        simp [hrow_mid i h1 h2]
  refine ⟨?_, ?_, hrow_last, ?_, ?_, hrow_mid⟩
  · rw [det_upperTriangular A htri]
    simp_rw [hdiag]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    simp only [↓reduceIte]
    have h1 : ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (if i = ⟨n - 1, by omega⟩ then δ else (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [h1, mul_one]
  · simp only [Matrix.trace, Matrix.diag]
    simp_rw [hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    simp only [↓reduceIte]
    have h1 : ∑ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (if i = ⟨n - 1, by omega⟩ then δ else (1 : ℝ)) = (n : ℝ) - 1 := by
      have hcongr : ∑ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
          (if i = ⟨n - 1, by omega⟩ then δ else (1 : ℝ)) =
          ∑ _i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  · intro i j hilt hjlt hij
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hj1 : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hij (hi_eq.trans (Fin.ext h).symm); omega
      rw [hi_eq, hrow0, hrow_mid j hj1 hjlt]
      have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hjn : j ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [dotProduct, e0, en, Pi.single_apply, hj0, hjn]
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hi1 : 1 ≤ i.val := by omega
        rw [hj_eq, hrow0, hrow_mid i hi1 hilt]
        have hi0' : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        have hin : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [dotProduct, e0, en, Pi.single_apply, hi0', hin]
      · rw [hrow_mid i (by omega) hilt, hrow_mid j (by omega) hjlt]
        simp [dotProduct, Pi.single_apply, hij.symm]
  · intro i hi
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
    rw [hi_eq, hrow0]
    have hdot : dotProduct (e0 + alphaConst n • en) (e0 + alphaConst n • en) = 1 + (alphaConst n) ^ 2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct]
      simp [e0, en, dotProduct, Pi.single_apply, h0n, h0n.symm]
      ring
    rw [hdot, alphaConst_sq hn]
    ring

/-- One splitting step for a single stage-`r` matrix (`1 ≤ r < n - 1`). -/
private lemma split_stage_matrix {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n - 1) {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsStageMatrix hn δ r F) :
    ∃ (a m : Fin n → ℝ), a ≠ 0 ∧ m ≠ 0 ∧
      IsStageMatrix hn δ (r + 1) (F + (1 - (1 / 2 : ℝ)) • Matrix.vecMulVec a m) ∧
      IsStageMatrix hn δ (r + 1) (F - (1 / 2 : ℝ) • Matrix.vecMulVec a m) := by
  obtain ⟨hF_det, hF_tr, hF_last, hF_orth, hF_len, hF_std⟩ := hF
  let last : Fin n := ⟨n - 1, by omega⟩
  let jr : Fin n := ⟨r, by omega⟩
  have hs_pos : 0 < sConst n := lt_trans zero_lt_one (sConst_gt_one hn)
  have hα_pos : 0 < alphaConst n := alphaConst_pos hn
  -- Choose unit vector k orthogonal to all first n - 1 rows of F
  let s : Set (Fin n) := { i | i ≠ last }
  let normRow : Fin n → ℝ := fun i => if i.val < r then sConst n else 1
  have hnormRow_pos : ∀ i, 0 < normRow i := fun i => by dsimp [normRow]; split_ifs <;> linarith
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 ((normRow i)⁻¹ • F i)
  have hw_orth : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hilt : i.val < n - 1 := by have : i.val ≠ n - 1 := fun h => hi (Fin.ext h); omega
    have hjlt : j.val < n - 1 := by have : j.val ≠ n - 1 := fun h => hj (Fin.ext h); omega
    change inner ℝ (w i) (w j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    have hinner : inner ℝ (w i) (w j) = (normRow i)⁻¹ * (normRow j)⁻¹ * dotProduct (F i) (F j) := by
      simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.smul_apply,
        smul_eq_mul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hir : i.val < r
      · simp only [normRow, hir, ↓reduceIte]
        rw [hF_len i hir]; field_simp [ne_of_gt hs_pos]
      · simp only [normRow, hir, ↓reduceIte, inv_one, one_mul]
        rw [hF_std i (not_lt.mp hir) hilt]
        simp [dotProduct, Pi.single_apply]
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      rw [hF_orth i j hilt hjlt hij]; simp [hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let k : Fin n → ℝ := fun c => (b last) c
  have hk_norm : dotProduct k k = 1 := by
    have h1 := (orthonormal_iff_ite.mp b.orthonormal) last last
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
    exact h1
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0] at hk_norm; simp [dotProduct] at hk_norm
  have hk_orth : ∀ i : Fin n, i.val < n - 1 → dotProduct (F i) k = 0 := by
    intro i hilt
    have hi_ne : i ≠ last := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i last
    simp only [hi_ne, ↓reduceIte, hb i hi_ne] at hinner
    have h1 : inner ℝ (w i) (b last) = (normRow i)⁻¹ * dotProduct (F i) k := by
      simp only [w, k, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.smul_apply,
        smul_eq_mul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    rw [h1] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left (inv_ne_zero (ne_of_gt (hnormRow_pos i)))
  have hk_r : k jr = 0 := by
    have h := hk_orth jr hrn
    rw [hF_std jr le_rfl hrn] at h
    simpa [dotProduct, Pi.single_apply] using h
  -- Set a = (2 * α) • e_r and m = k
  let a : Fin n → ℝ := (2 * alphaConst n) • Pi.single jr 1
  have ha_ne : a ≠ 0 := by
    intro h0
    have hval := congrFun h0 jr
    simp only [a, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at hval
    linarith
  -- Helper proving IsStageMatrix for F + sign * α • (e_r ⊗ k) where sign ∈ {1, -1}
  have hstep : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      IsStageMatrix hn δ (r + 1) (F + (sgn * alphaConst n) • Matrix.vecMulVec (Pi.single jr 1) k) := by
    intro sgn hsgn
    let G : Matrix (Fin n) (Fin n) ℝ := F + (sgn * alphaConst n) • Matrix.vecMulVec (Pi.single jr 1) k
    have hG_row_ne : ∀ i ≠ jr, G i = F i := fun i hi => by
      ext c; simp [G, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi]
    have hG_row_jr : G jr = Pi.single jr 1 + (sgn * alphaConst n) • k := by
      ext c
      have hFr : F jr c = (Pi.single jr (1 : ℝ) : Fin n → ℝ) c := congrFun (hF_std jr le_rfl hrn) c
      simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_eq_same,
        one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFr]
    have hG_det : G.det = δ := by
      have hupd : G = F.updateRow jr (F jr + (sgn * alphaConst n) • k) := by
        ext i c
        by_cases hi : i = jr
        · subst hi; simp [hG_row_jr, hF_std jr le_rfl hrn]
        · simp [hG_row_ne i hi, hi]
      have hself : F.updateRow jr (F jr) = F := by
        ext i c; by_cases hi : i = jr <;> simp [hi]
      rw [hupd, Matrix.det_updateRow_add, hself, Matrix.det_updateRow_smul, hF_det]
      have hcol0 : ∀ i : Fin n, (F.updateRow jr k) i jr = 0 := by
        intro i
        by_cases hi : i = jr
        · subst hi; simp [hk_r]
        · rw [Matrix.updateRow_ne hi]
          by_cases hil : i = last
          · subst hil
            have hne : jr ≠ last := fun h => by have := congrArg Fin.val h; dsimp [jr, last] at this; omega
            have hlast_c : F last jr = (δ • Pi.single last (1 : ℝ) : Fin n → ℝ) jr := congrFun hF_last jr
            simpa [Pi.single_eq_of_ne hne] using hlast_c
          · have hilt : i.val < n - 1 := by have : i.val ≠ n - 1 := fun h => hil (Fin.ext h); omega
            have horth := hF_orth i jr hilt hrn hi
            rw [hF_std jr le_rfl hrn] at horth
            simpa [dotProduct, Pi.single_apply] using horth
      have hdet0 : (F.updateRow jr k).det = 0 := by
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hprod0 : ∏ i : Fin n, (F.updateRow jr k) (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ jr) (hcol0 (σ jr))
        rw [hprod0, smul_zero]
      rw [hdet0, mul_zero, add_zero]
    have hG_tr : G.trace = (n : ℝ) - 1 + δ := by
      simp only [Matrix.trace, Matrix.diag, G, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_add_distrib]
      have h0 : ∑ i : Fin n, sgn * alphaConst n * ((Pi.single jr (1 : ℝ) : Fin n → ℝ) i * k i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i = jr
        · subst hi; simp [hk_r]
        · simp [Pi.single_eq_of_ne hi]
      rw [h0, add_zero]
      exact hF_tr
    have hG_last : G last = δ • Pi.single last 1 := by
      have hne : last ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [last, jr] at this; omega
      rw [hG_row_ne last hne, hF_last]
    have hG_orth : ∀ i j : Fin n, i.val < n - 1 → j.val < n - 1 → i ≠ j →
        dotProduct (G i) (G j) = 0 := by
      intro i j hilt hjlt hij
      by_cases hir : i = jr
      · subst hir
        rw [hG_row_jr, hG_row_ne j hij.symm, add_dotProduct, smul_dotProduct,
            ← hF_std jr le_rfl hrn, hF_orth jr j hrn hjlt hij,
            dotProduct_comm k (F j), hk_orth j hjlt]
        ring
      · by_cases hjr : j = jr
        · subst hjr
          rw [hG_row_ne i hir, hG_row_jr, dotProduct_add, dotProduct_smul,
              ← hF_std jr le_rfl hrn, hF_orth i jr hilt hrn hij, hk_orth i hilt]
          ring
        · rw [hG_row_ne i hir, hG_row_ne j hjr, hF_orth i j hilt hjlt hij]
    have hG_len : ∀ i : Fin n, i.val < r + 1 → dotProduct (G i) (G i) = (sConst n) ^ 2 := by
      intro i hi
      by_cases hir : i = jr
      · subst hir
        rw [hG_row_jr, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, smul_dotProduct]
        have h1 : dotProduct (Pi.single jr (1 : ℝ)) (Pi.single jr (1 : ℝ)) = 1 := by
          simp [dotProduct, Pi.single_apply]
        have h2 : dotProduct (Pi.single jr (1 : ℝ)) k = 0 := by
          simpa [dotProduct, Pi.single_apply] using hk_r
        have h3 : dotProduct k (Pi.single jr (1 : ℝ)) = 0 := by rw [dotProduct_comm]; exact h2
        rw [h1, h2, h3, hk_norm]
        simp only [smul_eq_mul]
        have hsq : (sgn * alphaConst n) * (sgn * alphaConst n) = (sConst n) ^ 2 - 1 := by
          calc (sgn * alphaConst n) * (sgn * alphaConst n)
              = sgn ^ 2 * (alphaConst n) ^ 2 := by ring
            _ = 1 * ((sConst n) ^ 2 - 1) := by rw [hsgn, alphaConst_sq hn]
            _ = (sConst n) ^ 2 - 1 := one_mul _
        linarith
      · have hilt : i.val < r := by
          have : i.val ≠ r := fun h => hir (Fin.ext h); omega
        rw [hG_row_ne i hir, hF_len i hilt]
    have hG_std : ∀ i : Fin n, r + 1 ≤ i.val → i.val < n - 1 → G i = Pi.single i 1 := by
      intro i hi1 hi2
      have hir : i ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [jr] at this; omega
      rw [hG_row_ne i hir, hF_std i (by omega) hi2]
    exact ⟨hG_det, hG_tr, hG_last, hG_orth, hG_len, hG_std⟩
  refine ⟨a, k, ha_ne, hk_ne, ?_, ?_⟩
  · have hP_eq : F + (1 - (1 / 2 : ℝ)) • Matrix.vecMulVec a k =
        F + ((1 : ℝ) * alphaConst n) • Matrix.vecMulVec (Pi.single jr 1) k := by
      ext i c; simp only [a, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hP_eq]; exact hstep 1 (by norm_num)
  · have hQ_eq : F - (1 / 2 : ℝ) • Matrix.vecMulVec a k =
        F + ((-1 : ℝ) * alphaConst n) • Matrix.vecMulVec (Pi.single jr 1) k := by
      ext i c; simp only [a, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hQ_eq]; exact hstep (-1) (by norm_num)

/-- Splitting all elements of a list `L` that satisfy `IsStageMatrix hn δ r` advances the stage
to `r + 1` while keeping `PosDetLaminate`. -/
private lemma split_all_stage {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n - 1)
    {F0 : Matrix (Fin n) (Fin n) ℝ}
    {pre mid : List (ℝ × Matrix (Fin n) (Fin n) ℝ)}
    (hL : PosDetLaminate n F0 (pre ++ mid))
    (hmid : ∀ p ∈ mid, IsStageMatrix hn δ r p.2) :
    ∃ mid' : List (ℝ × Matrix (Fin n) (Fin n) ℝ),
      PosDetLaminate n F0 (pre ++ mid') ∧
      (∀ p ∈ mid', IsStageMatrix hn δ (r + 1) p.2) ∧
      (mid'.map Prod.fst).sum = (mid.map Prod.fst).sum := by
  induction mid generalizing pre with
  | nil =>
    exact ⟨[], hL, fun _ h => by simp at h, rfl⟩
  | cons p rest ih =>
    obtain ⟨w, Fj⟩ := p
    have hFj : IsStageMatrix hn δ r Fj := hmid (w, Fj) (by simp)
    obtain ⟨a, m, ha, hm, hP_st, hQ_st⟩ := split_stage_matrix hn hδ0 hr1 hrn hFj
    let P := Fj + (1 - (1 / 2 : ℝ)) • Matrix.vecMulVec a m
    let Q := Fj - (1 / 2 : ℝ) • Matrix.vecMulVec a m
    have hP_det : 0 < P.det := by rw [hP_st.1]; exact hδ0
    have hQ_det : 0 < Q.det := by rw [hQ_st.1]; exact hδ0
    have hL1 : PosDetLaminate n F0 (pre ++ ((1 / 2 : ℝ) * w, P) :: ((1 - (1 / 2 : ℝ)) * w, Q) :: rest) :=
      PosDetLaminate.split hL a m ha hm (1 / 2) (by norm_num) (by norm_num) hP_det hQ_det
    have hL1' : PosDetLaminate n F0 ((pre ++ [((1 / 2 : ℝ) * w, P), ((1 - (1 / 2 : ℝ)) * w, Q)]) ++ rest) := by
      simpa [List.append_assoc] using hL1
    obtain ⟨rest', hL2, hrest'_st, hrest'_sum⟩ :=
      ih hL1' (fun q hq => hmid q (by simp [hq]))
    refine ⟨((1 / 2 : ℝ) * w, P) :: ((1 - (1 / 2 : ℝ)) * w, Q) :: rest',
      by simpa [List.append_assoc] using hL2, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hmem
      · exact hP_st
      · exact hQ_st
      · exact hrest'_st q hmem
    · simp only [List.map_cons, List.sum_cons]
      linarith

/-- Full laminate with average `I` for Section 3.3: one entry `(1 - t, B)` plus a list `leaves`
of total weight `t` whose matrices all satisfy Lemma 3.3's bounds. -/
theorem exists_rigidity_laminate {n : ℕ} (hn : 2 ≤ n) {δ t : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (leaves : List (ℝ × Matrix (Fin n) (Fin n) ℝ)),
      PosDetLaminate n 1 ((1 - t, B) :: leaves) ∧
      (leaves.map Prod.fst).sum = t ∧
      distSOSq B ≤ (t / (1 - t)) ^ 2 * ((alphaConst n) ^ 2 + (1 - δ) ^ 2) ∧
      (∀ p ∈ leaves,
        frobNormSq (p.2 - 1) = 2 * (1 + qConst n) - 2 * δ + δ ^ 2 ∧
        distSOSq p.2 ≤ 1 + (1 + δ) ^ 2) := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  let en : Fin n → ℝ := Pi.single ⟨n - 1, by omega⟩ 1
  let v : Fin n → ℝ := alphaConst n • e0 - (1 - δ) • en
  let A : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.vecMulVec v en
  let B : Matrix (Fin n) (Fin n) ℝ := 1 - (t / (1 - t)) • Matrix.vecMulVec v en
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hA_st : IsStageMatrix hn δ 1 A := isStageMatrix_A hn
  have hA_det : 0 < A.det := by rw [hA_st.1]; exact hδ0
  -- Compute det B = 1 + (t / (1 - t)) * (1 - δ) > 0
  have hB_det : 0 < B.det := by
    have htri : ∀ i j : Fin n, j.val < i.val → B i j = 0 := by
      intro i j hij
      have hj_ne : j ≠ ⟨n - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hij_ne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      simp [B, Matrix.one_apply_ne hij_ne, Matrix.vecMulVec_apply, en, Pi.single_eq_of_ne hj_ne]
    have hdiag : ∀ i : Fin n, B i i = if i = ⟨n - 1, by omega⟩ then 1 + (t / (1 - t)) * (1 - δ) else 1 := by
      intro i
      by_cases hi : i = ⟨n - 1, by omega⟩
      · subst hi
        simp only [B, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.vecMulVec_apply, v, e0, en, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h0n.symm, smul_eq_mul, mul_zero, zero_sub, mul_one, ↓reduceIte]
        ring
      · simp [B, Matrix.one_apply_eq, Matrix.vecMulVec_apply, en, Pi.single_eq_of_ne hi, hi]
    rw [det_upperTriangular B htri]
    simp_rw [hdiag]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    simp only [↓reduceIte]
    have h1 : ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (if i = ⟨n - 1, by omega⟩ then 1 + (t / (1 - t)) * (1 - δ) else (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [h1, mul_one]
    have : 0 < (t / (1 - t)) * (1 - δ) := mul_pos (div_pos ht0 h1t_pos) (sub_pos.mpr hδ1)
    linarith
  -- First split: 1 ↦ [(1 - t, B), (t, A)] using lam = 1 - t, a = -(1 / (1 - t)) • v, m = en
  let a0 : Fin n → ℝ := (-(1 / (1 - t))) • v
  have ha0_ne : a0 ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    simp only [a0, v, e0, en, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h0n, smul_eq_mul, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hval
    have hα := alphaConst_pos hn
    have : -(1 / (1 - t)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero (ne_of_gt h1t_pos))
    exact (mul_ne_zero this (ne_of_gt hα)) hval
  have hen_ne : en ≠ 0 := by
    intro h0; have := congrFun h0 ⟨n - 1, by omega⟩; simp [en] at this
  have hP0_eq : (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - (1 - t)) • Matrix.vecMulVec a0 en = B := by
    ext i j
    simp only [B, a0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt h1t_pos]; ring
  have hQ0_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - t) • Matrix.vecMulVec a0 en = A := by
    ext i j
    simp only [A, a0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt h1t_pos]; ring
  have hL0 : PosDetLaminate n 1 ([(1 - t, B)] ++ [(t, A)]) := by
    have h1 : PosDetLaminate n 1 ([] ++ (1, (1 : Matrix (Fin n) (Fin n) ℝ)) :: []) :=
      PosDetLaminate.single 1 (by simp)
    have h2 := PosDetLaminate.split h1 a0 en ha0_ne hen_ne (1 - t)
      h1t_pos (by linarith) (by rw [hP0_eq]; exact hB_det) (by rw [hQ0_eq]; exact hA_det)
    rw [hP0_eq, hQ0_eq] at h2
    simpa using h2
  -- Induct k from 0 to n - 2 to advance stage from 1 to n - 1
  have hind : ∀ k ≤ n - 2,
      ∃ mid : List (ℝ × Matrix (Fin n) (Fin n) ℝ),
        PosDetLaminate n 1 ([(1 - t, B)] ++ mid) ∧
        (∀ p ∈ mid, IsStageMatrix hn δ (1 + k) p.2) ∧
        (mid.map Prod.fst).sum = t := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[(t, A)], hL0, fun p hp => by simp at hp; rw [hp]; exact hA_st, by simp⟩
    | succ k ih =>
      obtain ⟨mid, hL_prev, hmid_st, hmid_sum⟩ := ih (by omega)
      obtain ⟨mid', hL_next, hmid'_st, hmid'_sum⟩ :=
        split_all_stage hn hδ0 (r := 1 + k) (by omega) (by omega) hL_prev hmid_st
      exact ⟨mid', hL_next, by simpa [add_assoc] using hmid'_st, hmid'_sum.trans hmid_sum⟩
  obtain ⟨leaves, hL_final, hleaves_st, hleaves_sum⟩ := hind (n - 2) le_rfl
  -- Bound distSOSq B ≤ |B - I|² = (t/(1-t))² * (α² + (1-δ)²)
  have hB_dist : distSOSq B ≤ (t / (1 - t)) ^ 2 * ((alphaConst n) ^ 2 + (1 - δ) ^ 2) := by
    refine le_trans (distSOSq_le_frobNormSq B 1) ?_
    change frobNormSq (B - 1) ≤ _
    have hsub : B - 1 = (-(t / (1 - t))) • Matrix.vecMulVec v en := by
      ext i j; simp [B, Matrix.vecMulVec_apply]
    rw [hsub]
    unfold frobNormSq
    have hsum : ∑ i : Fin n, ∑ j : Fin n, ((-(t / (1 - t))) * (v i * en j)) ^ 2 =
        (t / (1 - t)) ^ 2 * (∑ i : Fin n, (v i) ^ 2) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, ((-(t / (1 - t))) * (v i * en j)) ^ 2 =
          (t / (1 - t)) ^ 2 * (v i) ^ 2 := by
        intro i
        rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
        · simp [en]; ring
        · intro j _ hj; simp [en, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum]
    have hv_sq : ∑ i : Fin n, (v i) ^ 2 = (alphaConst n) ^ 2 + (1 - δ) ^ 2 := by
      have h0 : v ⟨0, by omega⟩ = alphaConst n := by simp [v, e0, en, h0n]
      have hn' : v ⟨n - 1, by omega⟩ = -(1 - δ) := by simp [v, e0, en, h0n.symm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0n.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩, (v i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [v, e0, en, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hin]
      rw [h0, hn', hrest]; ring
    simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hv_sq] using le_of_eq hsum
  refine ⟨B, leaves, by simpa using hL_final, hleaves_sum, hB_dist, fun p hp => ?_⟩
  have hst := hleaves_st p hp
  have h1n : 1 + (n - 2) = n - 1 := by omega
  rw [h1n] at hst
  exact lemma_3_3 hn hδ0 hδ1 p.2 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1

end Rigidity
