import Rigidity.Upper
/-! # Zeros of the scalar function, Maclaurin's inequality, and the scalar form of the small strain bound -/
open Finset

namespace Rigidity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem h_sq {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1) (v : ι → ℝ) :
    h q v = q * (∑ i, (v i - (1 + 1 / q)) ^ 2 - (1 + 1 / q) ^ 2) + 2 * ∏ i, v i := by
  have e : ∑ i, (v i - (1 + 1 / q)) ^ 2
      = ∑ i, v i ^ 2 - 2 * (1 + 1 / q) * ∑ i, v i + (q ^ 2 + 1) * (1 + 1 / q) ^ 2 := by
    rw [← hn, mul_sum, ← sum_sub_distrib]
    have : (Fintype.card ι : ℝ) * (1 + 1 / q) ^ 2 = ∑ _i : ι, (1 + 1 / q) ^ 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold h
  rw [e]; field_simp; ring

/-- At a zero of `h` with positive components every component solves `q t² − (1+q) t + P = 0`. -/
theorem h_critical {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1) (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (h0 : h q v = 0) (i : ι) :
    q * v i ^ 2 - (1 + q) * v i + ∏ j, v j = 0 := by
  set X := ∏ j ∈ univ.erase i, v j with hX
  have hP : ∏ j, v j = v i * X := (mul_prod_erase univ v (mem_univ i)).symm
  have hup : ∀ x : ℝ, h q (Function.update v i x)
      = h q v + q * (x ^ 2 - v i ^ 2) - 2 * (1 + q) * (x - v i) + 2 * (x - v i) * X := by
    intro x
    have a1 : ∑ j, (Function.update v i x) j ^ 2 = x ^ 2 + ∑ j ∈ univ.erase i, v j ^ 2 := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
    have a2 : ∑ j, (Function.update v i x) j = x + ∑ j ∈ univ.erase i, v j := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
    have a3 : ∏ j, (Function.update v i x) j = x * X := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]
    unfold h
    rw [a1, a2, a3, ← add_sum_erase univ (fun j => v j ^ 2) (mem_univ i),
      ← add_sum_erase univ v (mem_univ i), hP]
    ring
  set D := 2 * q * v i - 2 * (1 + q) + 2 * X with hD
  have key : ∀ t : ℝ, -v i ≤ t → 0 ≤ t * D + q * t ^ 2 := by
    intro t ht
    have h1 := h_nonneg hq hn _ (Function.update v i (v i + t)) rfl (by
      intro j
      by_cases hj : j = i
      · subst hj; simp; linarith
      · rw [Function.update_of_ne hj]; exact (hv j).le)
    rw [hup, h0] at h1
    rw [hD]; nlinarith
  have hvi := hv i
  have hD0 : D = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h1 := key (-D / (2 * q)) (by
        have : 0 < -D / (2 * q) := div_pos (by linarith) (by linarith)
        linarith)
      have : -D / (2 * q) * D + q * (-D / (2 * q)) ^ 2 = -(D ^ 2 / (4 * q)) := by field_simp; ring
      rw [this] at h1
      have : 0 < D ^ 2 / (4 * q) := by positivity
      linarith
    · set t := min (v i) (D / (2 * q)) with ht
      have ht0 : 0 < t := lt_min hvi (by positivity)
      have ht1 : t * (2 * q) ≤ D := by
        rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
      have h1 := key (-t) (by linarith [min_le_left (v i) (D / (2 * q))])
      nlinarith
  rw [hP]
  have : v i * D = 0 := by rw [hD0, mul_zero]
  rw [hD] at this
  linarith

/-- **Equality in the scalar inequality, `n ≥ 3`.** -/
theorem h_eq_zero {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1)
    (h3 : 3 ≤ Fintype.card ι) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (h0 : h q v = 0) :
    (∀ i, v i = 1) ∨ ∃ i, v i = 0 ∧ ∀ j, j ≠ i → v j = 1 + 1 / q := by
  by_cases hz : ∃ i, v i = 0
  · right
    obtain ⟨i, hi⟩ := hz
    refine ⟨i, hi, fun j hj => ?_⟩
    rw [h_sq hq hn, prod_eq_zero (mem_univ i) hi, ← add_sum_erase univ _ (mem_univ i), hi] at h0
    have h1 : ∑ k ∈ univ.erase i, (v k - (1 + 1 / q)) ^ 2 = 0 := by
      have : q * ∑ k ∈ univ.erase i, (v k - (1 + 1 / q)) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hq.ne'
    have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h1 j (mem_erase.2 ⟨hj, mem_univ j⟩)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]
  · left
    push Not at hz
    have hp : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hv i) (Ne.symm (hz i))
    have hc := h_critical hq hn v hp h0
    -- all components are equal
    have heq : ∀ i j, v i = v j := by
      intro i j
      by_contra hij
      have hne : j ≠ i := fun h => hij (by rw [h])
      have h1 := hc i
      have h2 := hc j
      have hs : v i + v j = 1 + 1 / q := by
        have : (v i - v j) * (q * (v i + v j) - (1 + q)) = 0 := by linear_combination h1 - h2
        have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)
        field_simp; linarith
      have hP : ∏ k, v k = q * (v i * v j) := by
        have : 1 + q = q * (v i + v j) := by rw [hs]; field_simp; ring
        rw [this] at h1; linarith
      rw [h_sq hq hn, ← add_sum_erase univ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hne, mem_univ j⟩), hP, ← hs] at h0
      obtain ⟨k, hk⟩ : ((univ.erase i).erase j).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨hne, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_univ]
        omega
      have h4 : ∑ k ∈ (univ.erase i).erase j, (v k - (v i + v j)) ^ 2 = 0 := by
        have : q * ∑ k ∈ (univ.erase i).erase j, (v k - (v i + v j)) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hq.ne'
      have h5 := pow_eq_zero_iff (two_ne_zero) |>.1
        ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h4 k hk)
      have h6 := hc k
      have h7 : v k = 1 + 1 / q := by linarith
      rw [h7] at h6
      have : 0 < ∏ k, v k := prod_pos fun k _ => hp k
      have : q * (1 + 1 / q) ^ 2 - (1 + q) * (1 + 1 / q) = 0 := by field_simp; ring
      linarith
    intro i
    have h1 := hc i
    have hP : ∏ k, v k = v i ^ Fintype.card ι := by
      rw [prod_congr rfl fun k _ => heq k i, prod_const, card_univ]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
    rw [hP, hm, pow_succ (v i) m] at h1
    have h2 : v i ^ m + q * v i = 1 + q := by
      have : v i * (v i ^ m + q * v i - (1 + q)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (hp i).ne']
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := pow_le_one₀ (n := m) (hv i) hl.le
      nlinarith
    · have := one_le_pow₀ (n := m) hl.le
      nlinarith

end Rigidity
