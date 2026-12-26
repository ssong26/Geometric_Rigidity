import Mathlib
/-! # The scalar inequality in the principal stretches -/
open Finset

namespace Rigidity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `q Σ vᵢ² − 2(1+q) Σ vᵢ + 2 Π vᵢ + q(1+q)²`. -/
noncomputable def h (q : ℝ) (v : ι → ℝ) : ℝ :=
  q * ∑ i, v i ^ 2 - 2 * (1 + q) * ∑ i, v i + 2 * ∏ i, v i + q * (1 + q) ^ 2

theorem bernoulli_ge (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 1 ≤ w i) :
    1 ≤ ∏ i ∈ s, w i ∧ 1 + ∑ i ∈ s, (w i - 1) ≤ ∏ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    have := hw a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 h1)]

theorem bernoulli_le (s : Finset ι) (w : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∀ i ∈ s, w i ≤ 1) :
    ∏ i ∈ s, w i ≤ 1 ∧ 1 + ∑ i ∈ s, (w i - 1) ≤ ∏ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => hw i (mem_insert_of_mem hi))
    have h3 := hw a (mem_insert_self a s)
    have h4 := h0 a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)]

/-- The case where Bernoulli applies to all coordinates but one. -/
theorem h_nonneg_of_bernoulli {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1)
    (v : ι → ℝ) (i : ι) (hz : 0 ≤ v i)
    (hb : 1 + ∑ j ∈ univ.erase i, (v j - 1) ≤ ∏ j ∈ univ.erase i, v j) : 0 ≤ h q v := by
  have hc : ((univ.erase i).card : ℝ) = q ^ 2 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), hn]
    simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := v)
  rw [hc] at hcs
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_one] at hb
  unfold h
  rw [← add_sum_erase univ (fun j => v j ^ 2) (mem_univ i), ← add_sum_erase univ v (mem_univ i),
    ← mul_prod_erase univ v (mem_univ i)]
  set S := ∑ j ∈ univ.erase i, v j
  set T := ∑ j ∈ univ.erase i, v j ^ 2
  set P := ∏ j ∈ univ.erase i, v j
  set z := v i
  have h1 : 0 ≤ (q ^ 2 * T - S ^ 2) / q := div_nonneg (by linarith) hq.le
  have h2 := mul_nonneg hz (sub_nonneg.2 hb)
  have h3 : 0 ≤ q * (1 + q - S / q - z) ^ 2 := by positivity
  have h4 : q * (z ^ 2 + T) - 2 * (1 + q) * (z + S) + 2 * (z * P) + q * (1 + q) ^ 2
      = (q ^ 2 * T - S ^ 2) / q + 2 * (z * (P - (1 + (S - q ^ 2)))) + q * (1 + q - S / q - z) ^ 2 := by
    field_simp; ring
  rw [h4]; positivity

theorem h_update (q : ℝ) (v : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ∃ P R : ℝ, ((∀ k, 0 ≤ v k) → 0 ≤ P) ∧ (P = ∏ k ∈ (univ.erase i).erase j, v k) ∧ ∀ x y : ℝ, h q (Function.update (Function.update v i x) j y)
      = q * (x ^ 2 + y ^ 2) - 2 * (1 + q) * (x + y) + 2 * (x * y * P) + R := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  refine ⟨∏ k ∈ (univ.erase i).erase j, v k, q * (∑ k ∈ (univ.erase i).erase j, v k ^ 2)
    - 2 * (1 + q) * (∑ k ∈ (univ.erase i).erase j, v k) + q * (1 + q) ^ 2,
    fun hv => prod_nonneg fun k _ => hv k, rfl, fun x y => ?_⟩
  set w := Function.update (Function.update v i x) j y
  have hwi : w i = x := by simp [w, hij]
  have hwj : w j = y := by simp [w]
  have hw : ∀ k ∈ (univ.erase i).erase j, w k = v k := by
    intro k hk
    have h1 := (mem_erase.1 hk).1
    have h2 := (mem_erase.1 (mem_erase.1 hk).2).1
    simp [w, h1, h2]
  unfold h
  rw [← add_sum_erase univ (fun k => w k ^ 2) (mem_univ i), ← add_sum_erase univ w (mem_univ i),
    ← mul_prod_erase univ w (mem_univ i), ← add_sum_erase _ (fun k => w k ^ 2) hj,
    ← add_sum_erase _ w hj, ← mul_prod_erase _ w hj, prod_congr rfl hw, sum_congr rfl hw,
    sum_congr rfl (fun k hk => by rw [hw k hk] : ∀ k ∈ (univ.erase i).erase j, w k ^ 2 = v k ^ 2),
    hwi, hwj]
  ring

theorem h_nonneg_of_zero {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1)
    (v : ι → ℝ) (i : ι) (hz : v i = 0) : 0 ≤ h q v := by
  have hc : ((univ.erase i).card : ℝ) = q ^ 2 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), hn]
    simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := v)
  rw [hc] at hcs
  unfold h
  rw [← add_sum_erase univ (fun j => v j ^ 2) (mem_univ i), ← add_sum_erase univ v (mem_univ i),
    prod_eq_zero (mem_univ i) hz, hz]
  set S := ∑ j ∈ univ.erase i, v j
  set T := ∑ j ∈ univ.erase i, v j ^ 2
  have h1 : 0 ≤ (q ^ 2 * T - S ^ 2) / q := div_nonneg (by linarith) hq.le
  have h4 : q * (0 ^ 2 + T) - 2 * (1 + q) * (0 + S) + 2 * 0 + q * (1 + q) ^ 2
      = (q ^ 2 * T - S ^ 2) / q + q * (1 + q - S / q) ^ 2 := by
    field_simp; ring
  rw [h4]; positivity

/-- The scalar inequality, for all nonnegative stretches. -/
theorem h_nonneg {q : ℝ} (hq : 0 < q) (hn : (Fintype.card ι : ℝ) = q ^ 2 + 1) :
    ∀ (m : ℕ) (v : ι → ℝ), (univ.filter fun i => v i ≠ 1).card = m → (∀ i, 0 ≤ v i) → 0 ≤ h q v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v hm hv
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by
    have : (0 : ℝ) < Fintype.card ι := by rw [hn]; positivity
    exact_mod_cast this)
  by_cases hA : ∃ i, ∀ j, j ≠ i → 1 ≤ v j
  · obtain ⟨i, hi⟩ := hA
    exact h_nonneg_of_bernoulli hq hn v i (hv i)
      (bernoulli_ge _ v fun j hj => hi j (mem_erase.1 hj).1).2
  by_cases hB : ∀ j, v j ≤ 1
  · obtain ⟨i⟩ := hne
    exact h_nonneg_of_bernoulli hq hn v i (hv i)
      (bernoulli_le _ v (fun j _ => hv j) fun j _ => hB j).2
  push Not at hA hB
  obtain ⟨c, hc⟩ := hB
  obtain ⟨i, hic, hi⟩ := hA c
  obtain ⟨k, hki, hk⟩ := hA i
  have hkc : k ≠ c := by rintro rfl; linarith
  -- moving a pair so that one more coordinate becomes `1`
  have step : ∀ (a b : ι) (x y : ℝ), a ≠ b → v a ≠ 1 → v b ≠ 1 → 0 ≤ x → 0 ≤ y → (x = 1 ∨ y = 1) →
      0 ≤ h q (Function.update (Function.update v a x) b y) := by
    intro a b x y hab ha hb hx hy hxy
    refine ih _ ?_ _ rfl ?_
    · rw [← hm]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · rcases hxy with h1 | h1
        · exact ⟨a, by simp [ha], by simp [hab, h1]⟩
        · exact ⟨b, by simp [hb], by simp [h1]⟩
      · intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl ⊢
        by_cases h1 : l = b
        · rw [h1]; exact hb
        by_cases h2 : l = a
        · rw [h2]; exact ha
        simpa [h1, h2] using hl
    · intro l
      by_cases h1 : l = b
      · subst h1; simpa using hy
      by_cases h2 : l = a
      · subst h2; simpa [h1] using hx
      simpa [h1, h2] using hv l
  have self : ∀ a b : ι, Function.update (Function.update v a (v a)) b (v b) = v := by
    intro a b; simp
  obtain ⟨P, R, hP0, hPe, hP⟩ := h_update q v hic
  obtain ⟨P', R', hP0', hPe', hP'⟩ := h_update q v (Ne.symm hki)
  have e1 := hP (v i) (v c)
  rw [self] at e1
  have e2 := hP' (v i) (v k)
  rw [self] at e2
  by_cases hPq : P ≤ q
  · -- bring `v i < 1 < v c` together
    rcases le_total (v i + v c) 2 with hs | hs
    · have := step i c (v i + v c - 1) 1 hic hi.ne hc.ne' (by linarith [hv i]) (by norm_num) (Or.inr rfl)
      rw [hP] at this
      have := mul_nonneg (sub_nonneg.2 hPq) (mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hi.le))
      rw [e1]; nlinarith
    · have := step i c 1 (v i + v c - 1) hic hi.ne hc.ne' (by norm_num) (by linarith [hv i]) (Or.inl rfl)
      rw [hP] at this
      have := mul_nonneg (sub_nonneg.2 hPq) (mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 hi.le))
      rw [e1]; nlinarith
  · -- spread `v i, v k < 1` apart
    push Not at hPq
    by_cases hi0 : v i = 0
    · exact h_nonneg_of_zero hq hn v i hi0
    by_cases hk0 : v k = 0
    · exact h_nonneg_of_zero hq hn v k hk0
    have hP'q : q ≤ P' := by
      have hX : ∃ X, P = v k * X ∧ P' = v c * X := by
        refine ⟨∏ l ∈ ((univ.erase i).erase c).erase k, v l, ?_, ?_⟩
        · rw [hPe, mul_prod_erase _ v (mem_erase.2 ⟨hkc, mem_erase.2 ⟨hki, mem_univ k⟩⟩)]
        · rw [hPe', erase_right_comm (a := c) (b := k),
            mul_prod_erase _ v (mem_erase.2 ⟨hkc.symm, mem_erase.2 ⟨hic.symm, mem_univ c⟩⟩)]
      obtain ⟨X, hX1, hX2⟩ := hX
      have hkpos : 0 < v k := lt_of_le_of_ne (hv k) (Ne.symm hk0)
      have hXpos : 0 < X := by
        by_contra hcon
        push Not at hcon
        nlinarith
      nlinarith
    rcases le_total (v i + v k) 1 with hs | hs
    · have h0 : 0 ≤ h q (Function.update (Function.update v i (v i + v k)) k 0) :=
        h_nonneg_of_zero hq hn _ k (by simp)
      rw [hP'] at h0
      have := mul_nonneg (sub_nonneg.2 hP'q) (mul_nonneg (hv i) (hv k))
      rw [e2]; nlinarith
    · have h0 := step i k 1 (v i + v k - 1) (Ne.symm hki) hi.ne hk.ne (by norm_num) (by linarith) (Or.inl rfl)
      rw [hP'] at h0
      have := mul_nonneg (sub_nonneg.2 hP'q) (mul_nonneg (sub_nonneg.2 hi.le) (sub_nonneg.2 hk.le))
      rw [e2]; nlinarith

end Rigidity
