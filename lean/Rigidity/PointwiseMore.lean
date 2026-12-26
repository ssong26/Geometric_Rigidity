import Rigidity.ScalarEq
import Rigidity.Maclaurin
/-! # Pointwise facts about `dist²(·, SO(n))` -/
open Finset Matrix

namespace Rigidity
variable {n : ℕ}

theorem exists_distSq (F : Mat n) : ∃ R ∈ SO n, distSq F = frobSq (F - R) := by
  obtain ⟨R, hR, hmin⟩ := isCompact_SO.exists_isMinOn ⟨1, one_mem_SO⟩
    ((continuous_frobSq.comp (continuous_const.sub continuous_id)).continuousOn :
      ContinuousOn (fun R : Mat n => frobSq (F - R)) (SO n))
  refine ⟨R, hR, le_antisymm (ciInf_le (bdd F) ⟨R, hR⟩) (le_ciInf fun R' => hmin R'.2)⟩

theorem frobSq_one : frobSq (1 : Mat n) = n := by rw [frobSq_eq_trace]; simp

theorem frobSq_eq_zero {A : Mat n} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j)).1 h i (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).1 h1 j (mem_univ j)
  simpa using h2

theorem frobSq_rot {R : Mat n} (hR : R ∈ SO n) (F : Mat n) : frobSq (Rᵀ * F) = frobSq F := by
  have hR1' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR.1
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc R, hR1', Matrix.one_mul]

theorem frobSq_sub_rot {R : Mat n} (hR : R ∈ SO n) (F : Mat n) :
    frobSq (F - R) = frobSq F - 2 * (Rᵀ * F).trace + n := by
  rw [frobSq_sub, frobSq_eq_trace R, hR.1]; simp

theorem frobSq_sub_one (F : Mat n) : frobSq (F - 1) = frobSq F - 2 * F.trace + n := by
  rw [frobSq_sub, frobSq_one]; simp

/-- Stretches adapted to the nearest rotation. -/
theorem exists_stretches_dist (F : Mat n) (hF : 0 ≤ F.det) :
    ∃ (R : Mat n) (v : Fin n → ℝ), R ∈ SO n ∧ (∀ i, 0 ≤ v i) ∧ frobSq F = ∑ i, v i ^ 2 ∧
      F.det = ∏ i, v i ∧ (Rᵀ * F).trace ≤ ∑ i, v i ∧
      distSq F = ∑ i, v i ^ 2 - 2 * (Rᵀ * F).trace + n := by
  obtain ⟨R, hR, hd⟩ := exists_distSq F
  have hdet : (Rᵀ * F).det = F.det := by rw [Matrix.det_mul, Matrix.det_transpose, hR.2, one_mul]
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_stretches (Rᵀ * F) (by rw [hdet]; exact hF)
  rw [frobSq_rot hR] at h1
  exact ⟨R, v, hR, hv, h1, by rw [← hdet, h2], h3, by rw [hd, frobSq_sub_rot hR, h1]⟩

theorem sum_sub_one_sq (v : Fin n → ℝ) : ∑ i, (v i - 1) ^ 2 = ∑ i, v i ^ 2 - 2 * ∑ i, v i + n := by
  have : ∑ i, (v i - 1) ^ 2 = ∑ i, (v i ^ 2 - 2 * v i + 1) := sum_congr rfl fun i _ => by ring
  rw [this, sum_add_distrib, sum_sub_distrib, mul_sum]; simp

theorem sum_stretch_le {F : Mat n} {R : Mat n} {v : Fin n → ℝ}
    (h3 : (Rᵀ * F).trace ≤ ∑ i, v i) (h4 : distSq F = ∑ i, v i ^ 2 - 2 * (Rᵀ * F).trace + n) :
    ∑ i, (v i - 1) ^ 2 ≤ distSq F := by
  rw [sum_sub_one_sq, h4]; linarith

/-- Equality in the pointwise inequality, `n ≥ 3`: the determinant is `0` or `1`, and if it is `1`
then `F` is a rotation. -/
theorem pointwise_eq (hn : 3 ≤ n) (F : Mat n) (hF : 0 ≤ F.det)
    (he : frobSq (F - 1) + 2 * (F - 1).trace - 2 * (F.det - 1) = (1 + √((n : ℝ) - 1)) * distSq F) :
    F.det ≤ 1 ∧ (F.det = 1 → distSq F = 0) := by
  have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsq : (n : ℝ) = √((n : ℝ) - 1) ^ 2 + 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  set q := √((n : ℝ) - 1)
  obtain ⟨R, v, hR, hv, h1, h2', h3, h4⟩ := exists_stretches_dist F hF
  have hh := h_nonneg hq (by simpa using hsq) _ v rfl hv
  have hle := sum_stretch_le h3 h4
  rw [frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, h1, h4, h2'] at he
  have hq1 : 0 ≤ (1 + q) * (∑ i, v i - (Rᵀ * F).trace) := mul_nonneg (by linarith) (by linarith)
  have hcub : (n : ℝ) * (q + 2) - 2 = q * (1 + q) ^ 2 := by rw [hsq]; ring
  have h0 : h q v = 0 := by
    have hd : h q v = q * ∑ i, v i ^ 2 - 2 * (1 + q) * ∑ i, v i + 2 * ∏ i, v i + q * (1 + q) ^ 2 := rfl
    nlinarith
  have htr : ∑ i, v i = (Rᵀ * F).trace := by
    have hd : h q v = q * ∑ i, v i ^ 2 - 2 * (1 + q) * ∑ i, v i + 2 * ∏ i, v i + q * (1 + q) ^ 2 := rfl
    have : (1 + q) * (∑ i, v i - (Rᵀ * F).trace) = 0 := by nlinarith
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  rcases h_eq_zero hq (by simpa using hsq) (by simpa using hn) v hv h0 with h | ⟨i, hi, _⟩
  · have : F.det = 1 := by rw [h2']; simp [h]
    refine ⟨this.le, fun _ => ?_⟩
    rw [h4, ← htr]; simp [h]; ring
  · have : F.det = 0 := by rw [h2']; exact prod_eq_zero (mem_univ i) hi
    rw [this]; exact ⟨zero_le_one, fun h => absurd h zero_ne_one⟩

theorem distSq_two (F : Mat 2) :
    distSq F = frobSq F + 2 - 2 * √(frobSq F + 2 * F.det) := by
  set a := F 0 0 + F 1 1 with ha
  set b := F 1 0 - F 0 1 with hb
  have hT : frobSq F + 2 * F.det = a ^ 2 + b ^ 2 := by
    rw [frobSq, Matrix.det_fin_two]; simp only [Fin.sum_univ_two]; rw [ha, hb]; ring
  rw [hT]
  set T := √(a ^ 2 + b ^ 2) with hTd
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : T ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  apply le_antisymm
  · obtain ⟨c, s, hcs, hv⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * a + s * b = T := by
      by_cases h : T = 0
      · have h1 : a ^ 2 + b ^ 2 = 0 := by rw [← hT2, h]; ring
        have h2 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have h3 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact ⟨1, 0, by norm_num, by rw [h, h2, h3]; ring⟩
      · refine ⟨a / T, b / T, ?_, ?_⟩
        · field_simp; exact hT2.symm
        · field_simp; linarith
    have hR : (!![c, -s; s, c] : Mat 2) ∈ SO 2 := by
      refine ⟨?_, by rw [Matrix.det_fin_two_of]; linarith⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    refine (ciInf_le (bdd F) ⟨_, hR⟩).trans (le_of_eq ?_)
    show frobSq (F - !![c, -s; s, c]) = _
    rw [frobSq_sub_rot hR, Matrix.trace_fin_two, ← hv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha, hb]; ring
  · refine le_ciInf fun R => ?_
    obtain ⟨R, hR⟩ := R
    show _ ≤ frobSq (F - R)
    rw [frobSq_sub_rot hR]
    have e00 := congrFun (congrFun hR.1 0) 0
    have e11 := congrFun (congrFun hR.1 1) 1
    have hd := hR.2
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
    rw [Matrix.det_fin_two] at hd
    have k0 : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
    have k1 : R 1 1 = R 0 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
    have k2 : R 0 1 = -R 1 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
    have k3 : (Rᵀ * F).trace = R 0 0 * a + R 1 0 * b := by
      rw [Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [k1, k2, ha, hb]; ring
    have k4 : R 0 0 * a + R 1 0 * b ≤ T := by
      refine Real.le_sqrt_of_sq_le ?_
      have : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by nlinarith
      nlinarith [sq_nonneg (R 0 0 * b - R 1 0 * a)]
    rw [k3]; push_cast; linarith

/-- The exact identity in the plane, without a condition on the determinant. -/
theorem plane_identity (F : Mat 2) :
    2 * distSq F - frobSq (F - 1) = (√(frobSq F + 2 * F.det) - 2) ^ 2
      + 2 * ((F - 1).trace - (F.det - 1)) := by
  have h0 : 0 ≤ frobSq F + 2 * F.det := by
    have : frobSq F + 2 * F.det = (F 0 0 + F 1 1) ^ 2 + (F 1 0 - F 0 1) ^ 2 := by
      rw [frobSq, Matrix.det_fin_two]; simp only [Fin.sum_univ_two]; ring
    rw [this]; positivity
  have h1 := Real.sq_sqrt h0
  rw [distSq_two, frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  push_cast
  nlinarith

/-- If `det F ≤ 0` then `F` has distance at least one from the rotations. -/
theorem one_le_distSq {F : Mat n} (hF : F.det ≤ 0) : 1 ≤ distSq F := by
  obtain ⟨R, hR, hd⟩ := exists_distSq F
  set E : Mat n := Rᵀ * F - 1 with hE
  have hdet : (1 + E).det ≤ 0 := by
    rw [hE, add_sub_cancel, Matrix.det_mul, Matrix.det_transpose, hR.2, one_mul]; exact hF
  have hEd : frobSq E = distSq F := by
    rw [hd, hE, ← hR.1, ← Matrix.mul_sub, frobSq_rot hR]
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn (fun t : ℝ => (1 + t • E).det) (Set.Icc 0 1) :=
    (Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hdet, by simp⟩)
  obtain ⟨x, hx, hx0⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hx1 : ∀ i, x i = -(t * ∑ j, E i j * x j) := by
    intro i
    have := congrFun hx0 i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mulVec, dotProduct] at this
    linarith
  set S := ∑ i, x i ^ 2 with hS
  have hSpos : 0 < S := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) fun h => hx ?_
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h.symm i (mem_univ i)
    simpa using this
  have h1 : S ≤ frobSq E * S := by
    calc S = ∑ i, t ^ 2 * (∑ j, E i j * x j) ^ 2 := by
          rw [hS]; refine sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hx1 i]
          ring
      _ ≤ ∑ i, 1 * ((∑ j, E i j ^ 2) * S) := by
          refine sum_le_sum fun i _ => ?_
          have := sum_mul_sq_le_sq_mul_sq univ (fun j => E i j) x
          exact mul_le_mul (pow_le_one₀ ht.1 ht.2) this (sq_nonneg _) zero_le_one
      _ = frobSq E * S := by rw [frobSq, sum_mul]; simp
  rw [hEd] at h1
  nlinarith

/-- Pointwise form of the small strain estimate. -/
theorem pointwise_small (hn : 1 ≤ n) {F : Mat n} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hF : distSq F ≤ ε ^ 2) :
    frobSq (F - 1) + 2 * (F - 1).trace - 2 * (F.det - 1) ≤ 2 * (1 + cConst n * ε) * distSq F := by
  have hdet : 0 ≤ F.det := by
    by_contra h
    have := one_le_distSq (not_le.1 h).le
    nlinarith
  obtain ⟨R, v, hR, hv, h1, h2, h3, h4⟩ := exists_stretches_dist F hdet
  have hle := sum_stretch_le h3 h4
  have ht := tail_bound hn (fun i => v i - 1) hε hε1.le (hle.trans hF)
  have hs : ∑ i, (v i - 1) = ∑ i, v i - n := by rw [sum_sub_distrib]; simp
  have hsq := sum_sub_one_sq v
  simp only [add_sub_cancel] at ht
  rw [← h2, hs] at ht
  set D := ∑ i, (v i - 1) ^ 2
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have := (abs_le.1 ht).1
  have h5 := mul_le_mul_of_nonneg_left hle (by have := cConst_nonneg n; positivity : 0 ≤ 2 * (1 + cConst n * ε))
  rw [frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, h1]
  refine le_trans ?_ h5
  nlinarith [sq_nonneg (∑ i, v i - n)]

end Rigidity
