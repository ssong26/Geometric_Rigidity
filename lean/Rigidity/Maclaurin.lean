import Rigidity.Upper
/-! # Maclaurin's inequality and the tail of `∏ (1 + dᵢ)` -/
open Finset

namespace Rigidity

/-- `(k+1) M m^k ≤ M^(k+1) + k m^(k+1)`. -/
theorem amgm_pow (k : ℕ) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) :
    (k + 1) * M * m ^ k ≤ M ^ (k + 1) + k * m ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hM
    have h2 : 0 ≤ (k + 1) * m ^ k * (M - m) ^ 2 := by positivity
    have e : (k + 1) * m ^ k * (M - m) ^ 2
        = (k + 1) * M * m ^ k * M - 2 * (k + 1) * M * m ^ (k + 1) + (k + 1) * m ^ (k + 2) := by ring
    have e1 : M * (M ^ (k + 1) + k * m ^ (k + 1)) = M ^ (k + 2) + k * M * m ^ (k + 1) := by ring
    have e2 : M * ((k + 1) * M * m ^ k) = (k + 1) * M * m ^ k * M := by ring
    rw [e1, e2] at h1
    push_cast
    nlinarith

theorem mac_step (k : ℕ) {A B T N m y : ℝ} (hN : 0 < N) (hm : 0 ≤ m) (hy : 0 ≤ y) (hT : 0 ≤ T)
    (c1 : T * (k + 1) = (N + 1) * A) (c2 : T = A + B) :
    B * m ^ (k + 1) + y * (A * m ^ k) ≤ T * ((y + N * m) / (N + 1)) ^ (k + 1) := by
  have hN1 : N + 1 ≠ 0 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (y + N * m) / (N + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hy' : y = (N + 1) * M - N * m := by
    rw [hM, mul_div_cancel₀ _ hN1]; ring
  rw [← hM]
  have hA : (N + 1) * A = T * (k + 1) := c1.symm
  have hB : B = T - A := by linarith
  have hid : B * m ^ (k + 1) + y * (A * m ^ k)
      = T * ((k + 1) * M * m ^ k - k * m ^ (k + 1)) := by
    rw [hB, hy']
    linear_combination (M * m ^ k - m ^ (k + 1)) * hA
  rw [hid]
  exact mul_le_mul_of_nonneg_left (by linarith [amgm_pow k hm hM0]) hT

/-- **Maclaurin's inequality**: `e_k(x) ≤ C(N,k) (mean x)^k` for nonnegative `x`. -/
theorem maclaurin {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) :
    (s.val.map x).esymm k ≤ (s.card.choose k : ℝ) * ((∑ i ∈ s, x i) / s.card) ^ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | insert a s ha ih =>
    have ih := ih fun i hi => hx i (mem_insert_of_mem hi)
    have ha0 := hx a (mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => hx i (mem_insert_of_mem hi)
    cases k with
    | zero => simp [Multiset.esymm]
    | succ k =>
      rw [insert_val_of_notMem ha, Multiset.map_cons, Multiset.esymm, Multiset.powersetCard_cons,
        Multiset.map_add, Multiset.sum_add, card_insert_of_notMem ha, sum_insert ha]
      have e1 : (Multiset.map Multiset.prod
          (Multiset.map (Multiset.cons (x a)) (Multiset.powersetCard k (s.val.map x)))).sum
          = x a * (s.val.map x).esymm k := by
        rw [Multiset.map_map, Multiset.esymm, ← Multiset.sum_map_mul_left]
        simp
      rw [e1]
      change (s.val.map x).esymm (k + 1) + _ ≤ _
      have i1 := ih (k + 1)
      have i2 := mul_le_mul_of_nonneg_left (ih k) ha0
      rcases Nat.eq_zero_or_pos s.card with hc | hc
      · have : s = ∅ := card_eq_zero.1 hc
        subst this
        simp at i1 i2 ⊢
        cases k <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
        positivity
      have hN : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 hc
      have hm0 : 0 ≤ (∑ i ∈ s, x i) / (s.card : ℝ) := div_nonneg hS hN.le
      have h1 := Nat.add_one_mul_choose_eq s.card k
      have h1' : ((s.card : ℝ) + 1) * (s.card.choose k : ℝ)
          = ((s.card + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
      have h2 : ((s.card + 1).choose (k + 1) : ℝ) = (s.card.choose k : ℝ) + (s.card.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ s.card k
      have h3 := mac_step k hN hm0 ha0 (by positivity) h1'.symm h2
      rw [mul_div_cancel₀ _ hN.ne'] at h3
      push_cast
      exact (add_le_add i1 i2).trans h3

/-- The constant of the small strain estimate: `c_n = ∑_{k=3}^n C(n,k) n^{-k/2}`. -/
noncomputable def cConst (n : ℕ) : ℝ := ∑ k ∈ Icc 3 n, (n.choose k : ℝ) / √(n : ℝ) ^ k

theorem cConst_nonneg (n : ℕ) : 0 ≤ cConst n := sum_nonneg fun _ _ => by positivity

theorem cConst_two : cConst 2 = 0 := by simp [cConst]

theorem cConst_three : cConst 3 = 1 / (3 * √3) := by
  have h : (√3 : ℝ) ^ 3 = 3 * √3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  simp [cConst, h]

theorem esymm_two_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) :
    ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, d i = ((∑ i ∈ s, d i) ^ 2 - ∑ i ∈ s, d i ^ 2) / 2 := by
  induction s using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert a s ha ih =>
    rw [powersetCard_succ_insert ha, sum_union, ih, sum_insert ha, sum_insert ha, sum_image,
      powersetCard_one, sum_map]
    · have : ∑ x ∈ s, ∏ i ∈ insert a ((⟨_, singleton_injective⟩ : ι ↪ Finset ι) x), d i = d a * ∑ x ∈ s, d x := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have : a ≠ x := fun h => ha (h ▸ hx)
        simp [this]
      rw [this]; ring
    · intro t ht t' ht' h
      have h1 : a ∉ t := fun h => ha ((mem_powersetCard.1 ht).1 h)
      have h2 : a ∉ t' := fun h => ha ((mem_powersetCard.1 ht').1 h)
      rw [← erase_insert h1, h, erase_insert h2]
    · rw [disjoint_left]
      intro t ht ht'
      obtain ⟨t', _, rfl⟩ := mem_image.1 ht'
      exact ha ((mem_powersetCard.1 ht).1 (mem_insert_self a t'))

/-- The terms of order at least three in `∏ (1 + dᵢ)` are small. -/
theorem tail_bound {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : ∑ i, d i ^ 2 ≤ ε ^ 2) :
    |∏ i, (1 + d i) - 1 - ∑ i, d i - ((∑ i, d i) ^ 2 - ∑ i, d i ^ 2) / 2|
      ≤ cConst n * ε * ∑ i, d i ^ 2 := by
  set e : ℕ → ℝ := fun k => ∑ t ∈ univ.powersetCard k, ∏ i ∈ t, d i with he
  set S := ∑ i, d i ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∏ i, (1 + d i) = ∑ k ∈ range (n + 1), e k := by
    rw [prod_one_add, sum_powerset, card_univ, Fintype.card_fin]
  have e0 : e 0 = 1 := by simp [he]
  have e1 : e 1 = ∑ i, d i := by simp [he, powersetCard_one]
  have e2 : e 2 = ((∑ i, d i) ^ 2 - ∑ i, d i ^ 2) / 2 := by
    simp only [he]; exact esymm_two_eq univ d
  have e_big : ∀ k, n < k → e k = 0 := fun k hk => by
    simp only [he]
    rw [powersetCard_eq_empty.2 (by simpa using hk), sum_empty]
  have hsum : ∏ i, (1 + d i) - 1 - ∑ i, d i - ((∑ i, d i) ^ 2 - ∑ i, d i ^ 2) / 2
      = ∑ k ∈ Icc 3 n, e k := by
    have : ∑ k ∈ range (n + 1), e k = ∑ k ∈ range (n + 3), e k := by
      refine sum_subset (range_mono (by omega)) fun k _ hk => e_big k (by simpa using hk)
    rw [← e2, hp, this, ← e0, ← e1, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
    have : ∑ k ∈ Ico (0 + 1 + 1 + 1) (n + 3), e k = ∑ k ∈ Icc 3 n, e k := by
      symm
      refine sum_subset (fun k hk => ?_) fun k hk hk' => e_big k ?_
      · simp only [mem_Icc, mem_Ico] at hk ⊢; omega
      · simp only [mem_Icc, mem_Ico] at hk hk'; omega
    rw [this]; ring
  have hk : ∀ k ∈ Icc 3 n, |e k| ≤ (n.choose k : ℝ) / √(n : ℝ) ^ k * (ε * S) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by have := (mem_Icc.1 hk).1; omega⟩
    have m1 : |e (m + 3)| ≤ (univ.val.map fun i => |d i|).esymm (m + 3) := by
      rw [esymm_map_val]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun t _ => abs_prod _ _
    have m2 := maclaurin (univ : Finset (Fin n)) (fun i => |d i|) (fun i _ => abs_nonneg _) (m + 3)
    rw [card_univ, Fintype.card_fin] at m2
    have m3 : (∑ i, |d i|) / n ≤ √S / √n := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => |d i|)
      simp only [sq_abs, card_univ, Fintype.card_fin] at h1
      have h2 : ∑ i, |d i| ≤ √n * √S := by
        rw [← Real.sqrt_mul hn0.le]
        exact Real.le_sqrt_of_sq_le h1
      rw [div_le_div_iff₀ hn0 (Real.sqrt_pos.2 hn0)]
      calc (∑ i, |d i|) * √n ≤ √n * √S * √n := by gcongr
        _ = √S * (√n * √n) := by ring
        _ = √S * n := by rw [Real.mul_self_sqrt hn0.le]
    have m4 : √S ≤ ε := by rw [← Real.sqrt_sq hε]; exact Real.sqrt_le_sqrt hd
    have m5 : √S ^ (m + 3) ≤ ε * S := by
      have h0 := Real.sqrt_nonneg S
      calc √S ^ (m + 3) = √S ^ m * √S * √S ^ 2 := by ring
        _ ≤ 1 * ε * √S ^ 2 := by
          gcongr
          exact pow_le_one₀ h0 (m4.trans hε1)
        _ = ε * S := by rw [Real.sq_sqrt hS0, one_mul]
    have m6 : 0 ≤ (∑ i, |d i|) / n := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hn0.le
    calc |e (m + 3)| ≤ (n.choose (m + 3) : ℝ) * ((∑ i, |d i|) / n) ^ (m + 3) := m1.trans m2
      _ ≤ (n.choose (m + 3) : ℝ) * (√S / √n) ^ (m + 3) := by gcongr
      _ = (n.choose (m + 3) : ℝ) / √(n : ℝ) ^ (m + 3) * √S ^ (m + 3) := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans (le_of_eq ?_))
  rw [← sum_mul, cConst]; ring

end Rigidity
