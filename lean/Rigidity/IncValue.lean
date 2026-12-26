import Rigidity.Incompressible
/-! # The numbers `M_n`: `M_2 = 2`, `M_n ≥ M_3 > 2`, and `M_3 = (18 + 3√3)/11` -/
open Finset

namespace Rigidity
variable {n : ℕ}

theorem le_incConst {M : ℝ} (hM : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → ∏ i, v i = 1 →
      ∑ i, v i ^ 2 - n ≤ M * ∑ i, (v i - 1) ^ 2) {r : ℝ} (hr : r ∈ incSet n) : r ≤ incConst n := by
  refine le_csSup ⟨M, ?_⟩ hr
  rintro r ⟨w, hw, hwp, hwne, rfl⟩
  rw [div_le_iff₀ (sum_sub_one_pos hwne)]; exact hM w hw hwp

theorem incConst_two : incConst 2 = 2 := by
  have up : ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → ∏ i, v i = 1 →
      ∑ i, v i ^ 2 - (2 : ℕ) ≤ 2 * ∑ i, (v i - 1) ^ 2 := by
    intro v _ hp
    simp only [Fin.sum_univ_two, Fin.prod_univ_two] at hp ⊢
    push_cast
    nlinarith [sq_nonneg (v 0 + v 1 - 2)]
  refine le_antisymm (csSup_le (incSet_nonempty le_rfl) ?_) ?_
  · rintro r ⟨v, hv, hp, hne, rfl⟩
    rw [div_le_iff₀ (sum_sub_one_pos hne)]; exact up v hv hp
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    -- the vector `(1 + t, 1 / (1 + t))`: the quotient is `2 - t² / (1 + (1 + t)²)`
    set t := min 1 (ε / 2) with ht
    have t0 : 0 < t := lt_min one_pos (by positivity)
    have t1 : t ≤ 1 := min_le_left _ _
    have t2 : t ≤ ε / 2 := min_le_right _ _
    have hs : (0:ℝ) < 1 + t := by linarith
    have hr : ((1 + t) ^ 2 + ((1 + t)⁻¹) ^ 2 - (2 : ℕ)) / ((1 + t - 1) ^ 2 + ((1 + t)⁻¹ - 1) ^ 2) ∈ incSet 2 := by
      refine ⟨![1 + t, (1 + t)⁻¹], ?_, ?_, ⟨0, ?_⟩, ?_⟩
      · intro i; fin_cases i <;> simp <;> positivity
      · simp [Fin.prod_univ_two, hs.ne']
      · simp [t0.ne']
      · simp [Fin.sum_univ_two]
    have h1 := le_incConst up hr
    have h2 : 2 - t ≤ ((1 + t) ^ 2 + ((1 + t)⁻¹) ^ 2 - (2 : ℕ)) / ((1 + t - 1) ^ 2 + ((1 + t)⁻¹ - 1) ^ 2) := by
      have e : ((1 + t) ^ 2 + ((1 + t)⁻¹) ^ 2 - (2 : ℕ)) / ((1 + t - 1) ^ 2 + ((1 + t)⁻¹ - 1) ^ 2)
          = 2 - t ^ 2 / (1 + (1 + t) ^ 2) := by
        have : (1 + t - 1) ^ 2 + ((1 + t)⁻¹ - 1) ^ 2 = t ^ 2 * (1 + (1 + t) ^ 2) / (1 + t) ^ 2 := by
          field_simp; ring
        rw [this]; push_cast; field_simp; ring
      rw [e]
      have : t ^ 2 / (1 + (1 + t) ^ 2) ≤ t := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos t0 2, pow_pos t0 3]
      linarith
    linarith

/-- Values at `(s, s, s⁻², 1, …, 1)`. -/
theorem incConst_ge (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    (2 * s ^ 2 + (s⁻¹ ^ 2) ^ 2 - 3) / (2 * (s - 1) ^ 2 + (s⁻¹ ^ 2 - 1) ^ 2) ≤ incConst n := by
  set o : Fin n := ⟨0, by omega⟩
  set l : Fin n := ⟨1, by omega⟩
  set j : Fin n := ⟨2, by omega⟩
  have h1 : l ≠ o := by simp [o, l]
  have h2 : j ≠ o := by simp [o, j]
  have h3 : j ≠ l := by simp [l, j]
  set v : Fin n → ℝ := fun i => if i = o then s else if i = l then s else if i = j then s⁻¹ ^ 2 else 1 with hv
  have hR : ∀ i ∈ ((univ.erase o).erase l).erase j, v i = 1 := fun i hi => by
    simp only [mem_erase, mem_univ, and_true] at hi
    simp [hv, hi.1, hi.2.1, hi.2.2]
  have vo : v o = s := by simp [hv]
  have vl : v l = s := by simp [hv]
  have vj : v j = s⁻¹ ^ 2 := by simp [hv, h2, h3]
  have m1 : l ∈ univ.erase o := mem_erase.2 ⟨h1, mem_univ l⟩
  have m2 : j ∈ (univ.erase o).erase l := mem_erase.2 ⟨h3, mem_erase.2 ⟨h2, mem_univ j⟩⟩
  have card : (((univ.erase o).erase l).erase j).card = n - 3 := by
    rw [card_erase_of_mem m2, card_erase_of_mem m1, card_erase_of_mem (mem_univ o), card_univ, Fintype.card_fin]
    omega
  have sm : ∀ g : ℝ → ℝ, ∑ i, g (v i) = g s + (g s + (g (s⁻¹ ^ 2) + (n - 3) * g 1)) := fun g => by
    rw [← add_sum_erase univ _ (mem_univ o), ← add_sum_erase _ _ m1, ← add_sum_erase _ _ m2, vo, vl, vj,
      sum_congr rfl fun i hi => by rw [hR i hi], sum_const, card, nsmul_eq_mul, Nat.cast_sub hn]
    norm_num
  refine (le_of_eq ?_).trans (le_incConst (M := incConst n) (fun w hw hp => inc_scalar hn w hw hp)
    ⟨v, fun i => ?_, ?_, ⟨o, by rw [vo]; exact hs1⟩, rfl⟩)
  · rw [sm (fun x => x ^ 2), sm (fun x => (x - 1) ^ 2)]
    congr 1 <;> ring
  · simp only [hv]; split_ifs <;> positivity
  · rw [← mul_prod_erase univ _ (mem_univ o), ← mul_prod_erase _ _ m1, ← mul_prod_erase _ _ m2, vo, vl, vj,
      prod_eq_one hR]
    field_simp

/-- **`M_n > 2` for `n ≥ 3`.** -/
theorem two_lt_incConst (hn : 3 ≤ n) : 2 < incConst n :=
  lt_of_lt_of_le (by norm_num) (incConst_ge hn (s := 3 / 2) (by norm_num) (by norm_num))

/-- The bound for two equal stretches: a sum of squares. -/
theorem inc_equal {r s : ℝ} (hr : r ^ 2 = 3) (hr0 : 0 < r) (hs : 0 < s) :
    11 * ((s + 1) ^ 2 * (2 * s ^ 2 + 1)) ≤ (18 + 3 * r) * (2 * s ^ 4 + s ^ 2 + 2 * s + 1) := by
  have h1 : 3 / 2 < r := by nlinarith
  have h2 : r < 2 := by nlinarith
  have h3 : 0 ≤ s ^ 2 + s * (4 * r - 6) + (2 - r) := by
    have := mul_pos hs (by linarith : 0 < 4 * r - 6); positivity
  have h4 : 0 ≤ (14 + 6 * r) * (s - r / 2 - 1 / 2) ^ 2 * (s ^ 2 + s * (4 * r - 6) + (2 - r)) := by positivity
  have e : (18 + 3 * r) * (2 * s ^ 4 + s ^ 2 + 2 * s + 1) - 11 * ((s + 1) ^ 2 * (2 * s ^ 2 + 1))
      = (14 + 6 * r) * (s - r / 2 - 1 / 2) ^ 2 * (s ^ 2 + s * (4 * r - 6) + (2 - r)) := by
    have h5 : r ^ 3 = 3 * r := by rw [pow_succ, hr]
    have h6 : r ^ 4 = 9 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
    ring_nf
    simp only [hr, h5, h6]
    ring
  linarith

set_option maxHeartbeats 1000000 in
/-- The case in which `z` is the smallest stretch. -/
theorem inc_three_aux {M x y z : ℝ} (hM : 11 * M = 18 + 3 * √3) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : x * y * z = 1) (hxz : z ≤ x) (hyz : z ≤ y) :
    x ^ 2 + y ^ 2 + z ^ 2 - 3 ≤ M * ((x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2) := by
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √3 := by positivity
  have hM2 : 2 < M := by nlinarith
  have z1 : z ≤ 1 := by
    by_contra h; push Not at h
    have a1 : 1 < x * y := by nlinarith
    nlinarith
  set s := √(x * y) with hs
  have hs2 : s ^ 2 = x * y := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hzs : z * s ^ 2 = 1 := by rw [hs2]; linarith
  have hs1 : 1 ≤ s := by nlinarith
  have ht : 2 * s ≤ x + y := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2 * s)]
  -- replace `x, y` by `s, s`
  have k1 : 0 ≤ (x + y - 2 * s) * ((M - 1) * (x + y + 2 * s) - 2 * M) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have hz' : z = s⁻¹ ^ 2 := by field_simp; linarith
  have k2 : 2 * s ^ 2 + z ^ 2 - 3 ≤ M * (2 * (s - 1) ^ 2 + (z - 1) ^ 2) := by
    have h1 := inc_equal hr hr0 hs0
    rw [← hM] at h1
    have h2 : 0 ≤ (s - 1) ^ 2 * (M * (2 * s ^ 4 + s ^ 2 + 2 * s + 1) - (s + 1) ^ 2 * (2 * s ^ 2 + 1)) / s ^ 4 := by
      have : 0 ≤ M * (2 * s ^ 4 + s ^ 2 + 2 * s + 1) - (s + 1) ^ 2 * (2 * s ^ 2 + 1) := by linarith
      positivity
    have e : M * (2 * (s - 1) ^ 2 + (z - 1) ^ 2) - (2 * s ^ 2 + z ^ 2 - 3)
        = (s - 1) ^ 2 * (M * (2 * s ^ 4 + s ^ 2 + 2 * s + 1) - (s + 1) ^ 2 * (2 * s ^ 2 + 1)) / s ^ 4 := by
      rw [hz']; field_simp; ring
    linarith
  nlinarith

/-- **`M_3 = (18 + 3√3)/11`.** -/
theorem incConst_three : incConst 3 = (18 + 3 * √3) / 11 := by
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √3 := by positivity
  refine le_antisymm (csSup_le (incSet_nonempty (by norm_num)) ?_) ?_
  · rintro r ⟨v, hv, hp, hne, rfl⟩
    rw [div_le_iff₀ (sum_sub_one_pos hne)]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hp ⊢
    push_cast
    have hM : 11 * ((18 + 3 * √3) / 11) = 18 + 3 * √3 := by ring
    have a0 := hv 0; have a1 := hv 1; have a2 := hv 2
    rcases le_total (v 0) (v 1) with h | h
    · rcases le_total (v 0) (v 2) with h' | h'
      · linarith [inc_three_aux hM a1 a2 a0 (by linarith) h h']
      · linarith [inc_three_aux hM a0 a1 a2 hp h' (h'.trans h)]
    · rcases le_total (v 1) (v 2) with h' | h'
      · linarith [inc_three_aux hM a0 a2 a1 (by linarith) h h']
      · linarith [inc_three_aux hM a0 a1 a2 hp (h'.trans h) h']
  · have h15 : 3 / 2 < √3 := by nlinarith
    refine (le_of_eq ?_).trans (incConst_ge (n := 3) le_rfl (s := (1 + √3) / 2) (by positivity) (by
      intro h; linarith))
    have hi : ((1 + √3) / 2)⁻¹ = √3 - 1 := by
      exact inv_eq_of_mul_eq_one_right (by nlinarith)
    rw [hi]
    have h3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hr]
    have h4 : √3 ^ 4 = 9 := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, hr]; norm_num
    have hd : 0 < 2 * ((1 + √3) / 2 - 1) ^ 2 + ((√3 - 1) ^ 2 - 1) ^ 2 := by
      have : 0 < (1 + √3) / 2 - 1 := by linarith
      positivity
    rw [div_eq_div_iff (by norm_num) hd.ne']
    ring_nf
    simp only [hr, h3, h4]
    have h5 : √3 ^ 5 = 9 * √3 := by rw [pow_succ, h4]
    simp only [h5]
    ring

end Rigidity
