import Rigidity.PointwiseMore
/-! # Incompressible deformations: a strictly smaller constant for `n ≥ 3` -/
open Finset Matrix

namespace Rigidity
variable {n : ℕ}

/-- The quotients whose supremum is `M_n`. -/
def incSet (n : ℕ) : Set ℝ := {r | ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∏ i, v i = 1 ∧ (∃ i, v i ≠ 1) ∧
  r = (∑ i, v i ^ 2 - n) / ∑ i, (v i - 1) ^ 2}

/-- `M_n`, the constant of the remark on incompressible deformations. -/
noncomputable def incConst (n : ℕ) : ℝ := sSup (incSet n)

theorem sum_sub_one_pos {v : Fin n → ℝ} (h : ∃ i, v i ≠ 1) : 0 < ∑ i, (v i - 1) ^ 2 := by
  obtain ⟨i, hi⟩ := h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by have := sub_ne_zero.2 hi; positivity⟩

/-- Near the identity the quotient is at most `2 (1 + c_n ε)`. -/
theorem inc_near (hn : 1 ≤ n) {v : Fin n → ℝ} (hp : ∏ i, v i = 1) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : ∑ i, (v i - 1) ^ 2 ≤ ε ^ 2) :
    ∑ i, v i ^ 2 - n ≤ 2 * (1 + cConst n * ε) * ∑ i, (v i - 1) ^ 2 := by
  have ht := tail_bound hn (fun i => v i - 1) hε hε1 hd
  have hs : ∑ i, (v i - 1) = ∑ i, v i - n := by rw [sum_sub_distrib]; simp
  have hsq := sum_sub_one_sq v
  simp only [add_sub_cancel] at ht
  rw [hp, hs] at ht
  have := (abs_le.1 ht).1
  nlinarith [sq_nonneg (∑ i, v i - n)]

theorem inc_far {v : Fin n → ℝ} (hd : 4 * (n : ℝ) ≤ ∑ i, (v i - 1) ^ 2) :
    ∑ i, v i ^ 2 - n ≤ 2 * ∑ i, (v i - 1) ^ 2 := by
  have hsq := sum_sub_one_sq v
  have hs : ∑ i, (v i - 1) = ∑ i, v i - n := by rw [sum_sub_distrib]; simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => v i - 1)
  simp only [card_univ, Fintype.card_fin] at hcs
  rw [hs] at hcs
  set D := ∑ i, (v i - 1) ^ 2
  set e := ∑ i, v i - (n : ℝ)
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have : 2 * e ≤ D := by
    refine le_of_sq_le_sq ?_ hD0
    nlinarith
  linarith

theorem exists_max_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hf : ContinuousOn f K) {c : ℝ} (h : ∀ v ∈ K, f v < c) : ∃ M < c, ∀ v ∈ K, f v ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨c - 1, by linarith, by simp⟩
  · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne hf
    exact ⟨f w, h w hw, fun v hv => hmax hv⟩

/-- There is a constant below `1 + √(n-1)` that bounds all quotients. -/
theorem inc_bound (hn : 3 ≤ n) : ∃ M < 1 + √((n : ℝ) - 1), 0 ≤ M ∧
    ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → ∏ i, v i = 1 →
      ∑ i, v i ^ 2 - n ≤ M * ∑ i, (v i - 1) ^ 2 := by
  have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsq : (n : ℝ) = √((n : ℝ) - 1) ^ 2 + 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hq1 : 1 < √((n : ℝ) - 1) := by nlinarith
  set q := √((n : ℝ) - 1)
  have hc := cConst_nonneg n
  obtain ⟨ε, hε, hε1, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * (1 + cConst n * ε) < 1 + q := by
    refine ⟨min 1 ((q - 1) / (4 * (cConst n + 1))), lt_min one_pos (div_pos (by linarith) (by positivity)),
      min_le_left _ _, ?_⟩
    have h1 : min 1 ((q - 1) / (4 * (cConst n + 1))) * (4 * (cConst n + 1)) ≤ q - 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h3 : 0 < min 1 ((q - 1) / (4 * (cConst n + 1))) := lt_min one_pos (div_pos (by linarith) (by positivity))
    nlinarith
  -- the compact middle region
  set K : Set (Fin n → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∏ i, v i = 1 ∧ (ε ^ 2 ≤ ∑ i, (v i - 1) ^ 2) ∧
    ∑ i, (v i - 1) ^ 2 ≤ 4 * (n : ℝ)} with hK
  have cD : Continuous fun v : Fin n → ℝ => ∑ i, (v i - 1) ^ 2 := by fun_prop
  have cN : Continuous fun v : Fin n → ℝ => ∑ i, v i ^ 2 - (n : ℝ) := by fun_prop
  have hKc : IsCompact K := by
    have hcl : IsClosed K := by
      simp only [hK, Set.ofPred_and]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_le continuous_const cD
      · exact isClosed_le cD continuous_const
    refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0:ℝ)) (b := 1 + 4 * (n : ℝ))).of_isClosed_subset hcl ?_
    intro v hv i _
    refine ⟨hv.1 i, ?_⟩
    have h1 : (v i - 1) ^ 2 ≤ 4 * (n : ℝ) :=
      (single_le_sum (f := fun i => (v i - 1) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)).trans hv.2.2.2
    nlinarith
  have hlt : ∀ v ∈ K, (∑ i, v i ^ 2 - n) / ∑ i, (v i - 1) ^ 2 < 1 + q := by
    intro v hv
    have hpos : 0 < ∑ i, (v i - 1) ^ 2 := lt_of_lt_of_le (by positivity) hv.2.2.1
    rw [div_lt_iff₀ hpos]
    have h0 := h_nonneg hq (by simpa using hsq) _ v rfl hv.1
    have hne : h q v ≠ 0 := by
      intro h0
      rcases h_eq_zero hq (by simpa using hsq) (by simpa using hn) v hv.1 h0 with h | ⟨i, hi, _⟩
      · simp [h] at hpos
      · have := hv.2.1
        rw [prod_eq_zero (mem_univ i) hi] at this
        exact zero_ne_one this
    have h1 : 0 < h q v := lt_of_le_of_ne h0 (Ne.symm hne)
    have hd : h q v = q * ∑ i, v i ^ 2 - 2 * (1 + q) * ∑ i, v i + 2 * ∏ i, v i + q * (1 + q) ^ 2 := rfl
    have hcub : (n : ℝ) * (q + 2) - 2 = q * (1 + q) ^ 2 := by rw [hsq]; ring
    rw [hv.2.1] at hd
    rw [sum_sub_one_sq]
    nlinarith
  have hcont : ContinuousOn (fun v : Fin n → ℝ => (∑ i, v i ^ 2 - n) / ∑ i, (v i - 1) ^ 2) K :=
    ContinuousOn.div cN.continuousOn cD.continuousOn fun v hv =>
      (lt_of_lt_of_le (by positivity) hv.2.2.1).ne'
  obtain ⟨M0, hM0, hM0'⟩ := exists_max_lt hKc hcont hlt
  refine ⟨max M0 (2 * (1 + cConst n * ε)), max_lt hM0 hεc,
    le_max_of_le_right (by positivity), fun v hv hp => ?_⟩
  have hD0 : 0 ≤ ∑ i, (v i - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases le_total (∑ i, (v i - 1) ^ 2) (ε ^ 2) with h1 | h1
  · exact (inc_near (by omega) hp hε.le hε1 h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0)
  rcases le_total (∑ i, (v i - 1) ^ 2) (4 * (n : ℝ)) with h3 | h3
  · have := hM0' v ⟨fun i => (hv i).le, hp, h1, h3⟩
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0)
  · refine (inc_far h3).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) hD0)
    nlinarith [mul_nonneg hc hε.le]

theorem incSet_nonempty (hn : 2 ≤ n) : (incSet n).Nonempty := by
  set o : Fin n := ⟨0, by omega⟩
  set l : Fin n := ⟨1, by omega⟩
  have hol : l ≠ o := by simp [o, l]
  refine ⟨_, fun i => if i = o then 2 else if i = l then 1 / 2 else 1, ?_, ?_, ⟨o, by simp⟩, rfl⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · rw [← mul_prod_erase univ _ (mem_univ o), ← mul_prod_erase _ _ (mem_erase.2 ⟨hol, mem_univ l⟩),
      prod_eq_one]
    · simp [hol]
    · intro i hi
      simp [(mem_erase.1 (mem_erase.1 hi).2).1, (mem_erase.1 hi).1]

/-- **`M_n < K_n` for `n ≥ 3`.** -/
theorem incConst_lt (hn : 3 ≤ n) : incConst n < 1 + √((n : ℝ) - 1) := by
  obtain ⟨M, hM, _, h⟩ := inc_bound hn
  refine lt_of_le_of_lt (csSup_le (incSet_nonempty (by omega)) ?_) hM
  rintro r ⟨v, hv, hp, hne, rfl⟩
  rw [div_le_iff₀ (sum_sub_one_pos hne)]; exact h v hv hp

theorem inc_scalar (hn : 3 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hp : ∏ i, v i = 1) :
    ∑ i, v i ^ 2 - n ≤ incConst n * ∑ i, (v i - 1) ^ 2 := by
  by_cases hne : ∃ i, v i ≠ 1
  · obtain ⟨M, hM, _, h⟩ := inc_bound hn
    rw [← div_le_iff₀ (sum_sub_one_pos hne)]
    refine le_csSup ⟨M, ?_⟩ ⟨v, hv, hp, hne, rfl⟩
    rintro r ⟨w, hw, hwp, hwne, rfl⟩
    rw [div_le_iff₀ (sum_sub_one_pos hwne)]; exact h w hw hwp
  · push Not at hne
    simp [hne]

/-- The quotient is at least one, because `Σ vᵢ ≥ n` when `Π vᵢ = 1`. -/
theorem incConst_nonneg (hn : 3 ≤ n) : 0 ≤ incConst n := by
  set o : Fin n := ⟨0, by omega⟩
  set l : Fin n := ⟨1, by omega⟩
  have hol : l ≠ o := by simp [o, l]
  set v : Fin n → ℝ := fun i => if i = o then 2 else if i = l then 1 / 2 else 1 with hvd
  have hv : ∀ i, 0 < v i := by intro i; simp only [hvd]; split_ifs <;> norm_num
  have vo : v o = 2 := by simp [hvd]
  have vl : v l = 1 / 2 := by simp [hvd, hol]
  have vi : ∀ i ∈ (univ.erase o).erase l, v i = 1 := fun i hi => by
    simp [hvd, (mem_erase.1 (mem_erase.1 hi).2).1, (mem_erase.1 hi).1]
  have hp : ∏ i, v i = 1 := by
    rw [← mul_prod_erase univ _ (mem_univ o), ← mul_prod_erase _ _ (mem_erase.2 ⟨hol, mem_univ l⟩),
      prod_eq_one vi, vo, vl]; norm_num
  have h1 := inc_scalar hn v hv hp
  have hc : (((univ.erase o).erase l).card : ℝ) = n - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hol, mem_univ l⟩), card_erase_of_mem (mem_univ o), card_univ,
      Fintype.card_fin, Nat.sub_sub, Nat.cast_sub (by omega)]; norm_num
  have h2 : ∑ i, v i ^ 2 = 4 + 1 / 4 + (n - 2) := by
    rw [← add_sum_erase univ _ (mem_univ o), ← add_sum_erase _ _ (mem_erase.2 ⟨hol, mem_univ l⟩),
      sum_congr rfl fun i hi => by rw [vi i hi, one_pow], sum_const, nsmul_eq_mul, hc, vo, vl]; ring
  rw [h2] at h1
  by_contra hneg
  have h3 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le
    (sum_nonneg fun i _ => sq_nonneg (v i - 1) : 0 ≤ ∑ i, (v i - 1) ^ 2)
  linarith

/-- Pointwise estimate for `det F = 1`. -/
theorem pointwise_inc (hn : 3 ≤ n) {F : Mat n} (hF : F.det = 1) :
    frobSq (F - 1) + 2 * (F - 1).trace ≤ incConst n * distSq F := by
  obtain ⟨R, v, hR, hv, h1, h2, h3, h4⟩ := exists_stretches_dist F (by rw [hF]; norm_num)
  have hle := sum_stretch_le h3 h4
  have hv' : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hv i) fun h => by
    rw [prod_eq_zero (mem_univ i) h.symm, hF] at h2; exact one_ne_zero h2
  have := inc_scalar hn v hv' (by rw [← h2, hF])
  rw [frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, h1]
  have := mul_le_mul_of_nonneg_left hle (incConst_nonneg hn)
  linarith

end Rigidity
