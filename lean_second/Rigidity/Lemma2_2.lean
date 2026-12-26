import Rigidity.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Matrix BigOperators RealInnerProductSpace

namespace Rigidity

/-! ### Singular values and SVD helpers for Lemma 2.2 -/

lemma singularValues_sq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (singularValues F i) ^ 2 = (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i := by
  unfold singularValues
  have hnn : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i :=
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg F i
  exact Real.sq_sqrt hnn

lemma sum_singularValues_sq {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, (singularValues F i) ^ 2) = frobNormSq F := by
  rw [frobNormSq_eq_trace_transpose_mul]
  have htr : (Fᵀ * F).trace = ∑ i : Fin n, (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i := by
    calc (Fᵀ * F).trace = (Fᴴ * F).trace := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ∑ i : Fin n, (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i :=
        (Matrix.isHermitian_conjTranspose_mul_self F).trace_eq_sum_eigenvalues
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => singularValues_sq F i

lemma prod_singularValues {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (hdet : 0 ≤ F.det) :
    (∏ i : Fin n, singularValues F i) = F.det := by
  have hprod_nn : 0 ≤ ∏ i : Fin n, singularValues F i :=
    Finset.prod_nonneg fun i _ => singularValues_nonneg F i
  have hsq : (∏ i : Fin n, singularValues F i) ^ 2 = F.det ^ 2 := by
    rw [← Finset.prod_pow]
    have hdet2 : (Fᵀ * F).det = ∏ i : Fin n, (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues i := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_conjTranspose_mul_self F).det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet2
    rw [hdet2]
    exact Finset.prod_congr rfl fun i _ => singularValues_sq F i
  nlinarith [sq_nonneg ((∏ i : Fin n, singularValues F i) - F.det)]

private lemma orth_mul_transpose {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) : W * Wᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hW

private lemma transpose_mul_orth {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Wᵀ * W = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hW

/-- Any entry of an orthogonal matrix is at most `1`. -/
private lemma orth_entry_le_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    W i j ≤ 1 := by
  have hrow : (W * Wᵀ) i i = 1 := by
    rw [orth_mul_transpose hW, Matrix.one_apply_eq]
  have hsum : ∑ k : Fin n, (W i k) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hrow
  have hle : (W i j) ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (W i k)) (Finset.mem_univ j)
  nlinarith

/-- Real SVD: for any `F : Matrix (Fin n) (Fin n) ℝ`, there exist orthogonal `U, V ∈ O(n)`
such that `F = U * diagonal (singularValues F) * Vᵀ`. -/
private lemma exists_svd {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      F = U * Matrix.diagonal (singularValues F) * Vᵀ := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self F
  let v := singularValues F
  let V : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hH.eigenvectorUnitary.2
  have hV_mul : V * Vᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hV_orth
  have hV_mul' : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hV_orth
  -- Vᵀ * (Fᵀ * F) * V = diagonal (v^2)
  have hdiag : Vᵀ * (Fᵀ * F) * V = Matrix.diagonal (fun i => (v i) ^ 2) := by
    have hspec : Fᵀ * F = V * Matrix.diagonal hH.eigenvalues * Vᵀ := by
      have h := hH.spectral_theorem
      have h' : Fᴴ * F = V * Matrix.diagonal hH.eigenvalues * Vᵀ := by
        simpa [Unitary.conjStarAlgAut_apply, V, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using h
      exact (by rw [Matrix.conjTranspose_eq_transpose_of_trivial] : Fᵀ * F = Fᴴ * F).trans h'
    calc Vᵀ * (Fᵀ * F) * V
        = Vᵀ * (V * Matrix.diagonal hH.eigenvalues * Vᵀ) * V := by rw [hspec]
      _ = (Vᵀ * V) * Matrix.diagonal hH.eigenvalues * (Vᵀ * V) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by rw [hV_mul', Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => (v i) ^ 2) := by
          congr 1; ext i; exact (singularValues_sq F i).symm
  -- Column j of F * V is c_j = (F * V)ᵀ j = fun r => (F * V) r j
  let FV : Matrix (Fin n) (Fin n) ℝ := F * V
  have hFV_dot : ∀ i j : Fin n, dotProduct (FVᵀ i) (FVᵀ j) = if i = j then (v i) ^ 2 else 0 := by
    intro i j
    have h1 : (FVᵀ * FV) i j = dotProduct (FVᵀ i) (FVᵀ j) := by
      simp [Matrix.mul_apply, dotProduct, Matrix.transpose_apply]
    have h2 : FVᵀ * FV = Vᵀ * (Fᵀ * F) * V := by
      simp [FV, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← h1, h2, hdiag, Matrix.diagonal_apply]
  -- Define candidate orthonormal vectors on s = {i | 0 < v i}
  let s : Set (Fin n) := { i | 0 < v i }
  let w : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => WithLp.toLp 2 ((v j)⁻¹ • (FVᵀ j))
  have hw_orth : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change inner ℝ (w i) (w j) = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    have hi_pos : 0 < v i := hi
    have hj_pos : 0 < v j := hj
    have hinner : inner ℝ (w i) (w j) = (v i)⁻¹ * (v j)⁻¹ * dotProduct (FVᵀ i) (FVᵀ j) := by
      simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.smul_apply,
        smul_eq_mul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hinner, hFV_dot i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [ne_of_gt hi_pos]
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  -- Build U with columns b j
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => (b j) r
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i j
    have hdot : (Uᵀ * U) i j = inner ℝ (b i) (b j) := by
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdot, hinner, Matrix.one_apply]
  have hFV_eq : F * V = U * Matrix.diagonal v := by
    ext r j
    rw [Matrix.mul_diagonal]
    change FV r j = (b j) r * v j
    by_cases hj : 0 < v j
    · have hbj : b j = w j := hb j hj
      rw [hbj]
      simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      field_simp [ne_of_gt hj]
    · have hvj0 : v j = 0 := le_antisymm (not_lt.mp hj) (singularValues_nonneg F j)
      rw [hvj0, mul_zero]
      have hdot0 : dotProduct (FVᵀ j) (FVᵀ j) = 0 := by
        simp [hFV_dot j j, hvj0]
      have hsum0 : ∑ k : Fin n, (FV k j) ^ 2 = 0 := by
        simpa [dotProduct, Matrix.transpose_apply, sq] using hdot0
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (FV k j)).mp hsum0 r
        (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hsq0
  refine ⟨U, V, hU_orth, hV_orth, ?_⟩
  calc F = F * (V * Vᵀ) := by rw [hV_mul, Matrix.mul_one]
    _ = (F * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = U * Matrix.diagonal v * Vᵀ := by rw [hFV_eq]

/-- For `det F ≥ 0`, `dist²(F, SO(n)) = ∑ v_i² - 2 ∑ v_i + n`. -/
lemma distSOSq_eq_of_det_nonneg {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (hdet : 0 ≤ F.det) :
    distSOSq F = (∑ i : Fin n, (singularValues F i) ^ 2) - 2 * (∑ i : Fin n, singularValues F i) + (n : ℝ) := by
  let v := singularValues F
  obtain ⟨U, V, hU, hV, hF⟩ := exists_svd F
  have hU' : Uᵀ * U = 1 := transpose_mul_orth hU
  have hV' : Vᵀ * V = 1 := transpose_mul_orth hV
  -- Lower bound: for every R ∈ SO(n), tr(Rᵀ F) ≤ ∑ v_i
  have htrace_le : ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (R.1ᵀ * F).trace ≤ ∑ i : Fin n, v i := by
    intro R
    have hR_orth : R.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
    have hRt_orth : R.1ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact transpose_mul_orth hR_orth
    have hVt_orth : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact hV'
    let W : Matrix (Fin n) (Fin n) ℝ := Vᵀ * R.1ᵀ * U
    have hW_orth : W ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem
        ((Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hVt_orth hRt_orth) hU
    have htr : (R.1ᵀ * F).trace = (W * Matrix.diagonal v).trace := by
      calc (R.1ᵀ * F).trace
          = (R.1ᵀ * (U * Matrix.diagonal v * Vᵀ)).trace := by rw [hF]
        _ = ((R.1ᵀ * U * Matrix.diagonal v) * Vᵀ).trace := by simp [Matrix.mul_assoc]
        _ = (Vᵀ * (R.1ᵀ * U * Matrix.diagonal v)).trace := Matrix.trace_mul_comm _ _
        _ = (W * Matrix.diagonal v).trace := by simp [W, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : W i i ≤ 1 := orth_entry_le_one hW_orth i i
    have hv : 0 ≤ v i := singularValues_nonneg F i
    nlinarith
  -- Upper bound: exhibit R ∈ SO(n) with tr(Rᵀ F) = ∑ v_i
  have hexists_R : ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (R.1ᵀ * F).trace = ∑ i : Fin n, v i := by
    let R0 : Matrix (Fin n) (Fin n) ℝ := U * Vᵀ
    have hVt_orth : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hV'
    have hR0_orth : R0 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hU hVt_orth
    have hR0_det_sq : R0.det ^ 2 = 1 := by
      have h1 : (R0 * R0ᵀ).det = 1 := by
        rw [orth_mul_transpose hR0_orth, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
      exact h1
    rcases sq_eq_one_iff.mp hR0_det_sq with hdet1 | hdetm1
    · refine ⟨⟨R0, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR0_orth, hdet1⟩⟩, ?_⟩
      have hmul : R0ᵀ * F = V * Matrix.diagonal v * Vᵀ := by
        calc R0ᵀ * F = (V * Uᵀ) * (U * Matrix.diagonal v * Vᵀ) := by
              rw [hF]; simp [R0, Matrix.transpose_mul]; rfl
          _ = V * (Uᵀ * U) * Matrix.diagonal v * Vᵀ := by simp [Matrix.mul_assoc]
          _ = V * Matrix.diagonal v * Vᵀ := by rw [hU', Matrix.mul_one]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul,
          Matrix.trace_diagonal]
    · -- det R0 = -1, so det F = -∏ v_i ≥ 0 forces some v_{i₀} = 0
      have hdetF : F.det = R0.det * (∏ i : Fin n, v i) := by
        calc F.det = (U * Matrix.diagonal v * Vᵀ).det := by rw [hF]
          _ = U.det * (Matrix.diagonal v).det * Vᵀ.det := by simp [Matrix.det_mul]
          _ = (U.det * Vᵀ.det) * (Matrix.diagonal v).det := by ring
          _ = R0.det * (∏ i : Fin n, v i) := by simp [R0, Matrix.det_mul, Matrix.det_diagonal]
      rw [hdetm1] at hdetF
      have hprod0 : ∏ i : Fin n, v i = 0 := by
        have hnn : 0 ≤ ∏ i : Fin n, v i := Finset.prod_nonneg fun i _ => singularValues_nonneg F i
        linarith
      obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
      let J : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => if i = i₀ then -1 else 1)
      have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        simp only [J, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; split_ifs <;> norm_num
        · simp [hij]
      have hJ_det : J.det = -1 := by
        rw [Matrix.det_diagonal]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        have hrest : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest, mul_one]
      have hJ_diag : J * Matrix.diagonal v = Matrix.diagonal v := by
        ext i j
        simp only [J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = i₀
          · subst hi; simp [hi₀]
          · simp [hi]
        · simp [hij]
      let R1 : Matrix (Fin n) (Fin n) ℝ := U * J * Vᵀ
      have hR1_orth : R1 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem
          ((Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hU hJ_orth) hVt_orth
      have hR1_det : R1.det = 1 := by
        calc R1.det = U.det * J.det * Vᵀ.det := by simp [R1, Matrix.det_mul]
          _ = (U.det * Vᵀ.det) * J.det := by ring
          _ = R0.det * J.det := by simp [R0, Matrix.det_mul]
          _ = (-1) * (-1) := by rw [hdetm1, hJ_det]
          _ = 1 := by norm_num
      refine ⟨⟨R1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR1_orth, hR1_det⟩⟩, ?_⟩
      have hmul : R1ᵀ * F = V * Matrix.diagonal v * Vᵀ := by
        calc R1ᵀ * F = (V * Jᵀ * Uᵀ) * (U * Matrix.diagonal v * Vᵀ) := by
              rw [hF]; simp [R1, Matrix.transpose_mul, Matrix.mul_assoc]; rfl
          _ = V * J * (Uᵀ * U) * Matrix.diagonal v * Vᵀ := by
              simp [J, Matrix.diagonal_transpose, Matrix.mul_assoc]
          _ = V * (J * Matrix.diagonal v) * Vᵀ := by
              rw [hU', Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = V * Matrix.diagonal v * Vᵀ := by rw [hJ_diag]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul,
          Matrix.trace_diagonal]
  -- Combine lower and upper bounds
  have hsum_sq : frobNormSq F = ∑ i : Fin n, (v i) ^ 2 := (sum_singularValues_sq F).symm
  have htarget_nn : 0 ≤ (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, v i) + (n : ℝ) := by
    have : (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, v i) + (n : ℝ) =
        ∑ i : Fin n, (v i - 1) ^ 2 := by
      have h1 : ∑ i : Fin n, (v i - 1) ^ 2 =
          (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, v i) + ∑ _i : Fin n, (1 : ℝ) := by
        calc ∑ i : Fin n, (v i - 1) ^ 2
            = ∑ i : Fin n, ((v i) ^ 2 - 2 * v i + 1) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin n, (v i) ^ 2) - (∑ i : Fin n, 2 * v i) + ∑ _i : Fin n, (1 : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, v i) + ∑ _i : Fin n, (1 : ℝ) := by
              rw [← Finset.mul_sum]
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [this]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  apply le_antisymm
  · obtain ⟨R, hRtr⟩ := hexists_R
    have hle := distSOSq_le_frobNormSq F R
    rw [frobNormSq_sub_eq, hsum_sq, hRtr,
        frobNormSq_orth (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1] at hle
    exact hle
  · apply le_distSOSq_of_forall F htarget_nn
    intro R
    rw [frobNormSq_sub_eq, hsum_sq,
        frobNormSq_orth (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1]
    linarith [htrace_le R]

/-! ### Main result of Section 2.2 (Lemma 2.2) -/

/-- **Lemma 2.2** (Paper: Lemma `pointwise`): For `n ≥ 2` and `F ∈ ℝ^{n×n}` with `det F ≥ 0`,
`K_n dist²(F, SO(n)) - |F - I|² = h(v) + 2 [tr(F - I) - (det F - 1)]`. -/
theorem lemma_2_2 {n : ℕ} (hn : 2 ≤ n) (F : Matrix (Fin n) (Fin n) ℝ) (hdet : 0 ≤ F.det) :
    KConst n * distSOSq F - frobNormSq (F - 1) =
      hScalar (singularValues F) + 2 * ((F - 1).trace - (F.det - 1)) := by
  have hdist := distSOSq_eq_of_det_nonneg F hdet
  have hnorm : frobNormSq (F - 1) = (∑ i : Fin n, (singularValues F i) ^ 2) - 2 * F.trace + (n : ℝ) := by
    rw [frobNormSq_sub_one, sum_singularValues_sq]
  have hprod : (∏ i : Fin n, singularValues F i) = F.det := prod_singularValues F hdet
  have htr : (F - 1).trace = F.trace - (n : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
  rw [hdist, hnorm, htr]
  unfold KConst hScalar
  rw [hprod]
  nlinarith

end Rigidity
