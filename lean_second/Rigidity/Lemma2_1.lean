import Rigidity.Defs
import Mathlib.Topology.Order.Compact

open scoped BigOperators

namespace Rigidity

/-! ### Helper lemmas for Lemma 2.1 -/

private lemma hScalar_ones {n : ℕ} (hn : 2 ≤ n) :
    hScalar (fun _ : Fin n => (1 : ℝ)) = 0 := by
  unfold hScalar
  have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.prod_const_one]
  nlinarith

/-- Case 1: if some component vanishes, `h(v)` is a sum of squares. -/
private lemma hScalar_of_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    {i₀ : Fin n} (hi₀ : v i₀ = 0) :
    hScalar v = qConst n * ∑ i ∈ Finset.univ.erase i₀, (v i - (1 + 1 / qConst n)) ^ 2 := by
  have hq_pos : 0 < qConst n := qConst_pos hn
  have hq_ne : qConst n ≠ 0 := ne_of_gt hq_pos
  have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
  have hprod : (∏ i : Fin n, v i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
  have hsum2 : (∑ i : Fin n, (v i) ^ 2) = ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, zero_pow two_ne_zero, zero_add]
  have hsum1 : (∑ i : Fin n, v i) = ∑ i ∈ Finset.univ.erase i₀, v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, zero_add]
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = (qConst n) ^ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one, hq2]
  unfold hScalar
  rw [hprod, hsum2, hsum1]
  have hexp :
      ∑ i ∈ Finset.univ.erase i₀, (v i - (1 + 1 / qConst n)) ^ 2 =
      (∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2)
        - 2 * (1 + 1 / qConst n) * (∑ i ∈ Finset.univ.erase i₀, v i)
        + ((Finset.univ.erase i₀).card : ℝ) * (1 + 1 / qConst n) ^ 2 := by
    calc ∑ i ∈ Finset.univ.erase i₀, (v i - (1 + 1 / qConst n)) ^ 2
        = ∑ i ∈ Finset.univ.erase i₀,
            ((v i) ^ 2 - 2 * (1 + 1 / qConst n) * v i + (1 + 1 / qConst n) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2)
            - (∑ i ∈ Finset.univ.erase i₀, 2 * (1 + 1 / qConst n) * v i)
            + (∑ _i ∈ Finset.univ.erase i₀, (1 + 1 / qConst n) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2)
            - 2 * (1 + 1 / qConst n) * (∑ i ∈ Finset.univ.erase i₀, v i)
            + ((Finset.univ.erase i₀).card : ℝ) * (1 + 1 / qConst n) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hcard]
  field_simp [hq_ne]
  ring

/-- Updating two coordinates `(i, j)` at constant sum changes `h` affinely in `(x - y)^2`. -/
private lemma hScalar_update_two {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ) (hsum : x + y = v i + v j) :
    let v' := Function.update (Function.update v i x) j y
    let Pij := ∏ k ∈ (Finset.univ.erase j).erase i, v k
    hScalar v' - hScalar v = (qConst n - Pij) / 2 * ((x - y) ^ 2 - (v i - v j) ^ 2) := by
  intro v' Pij
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hv'_i : v' i = x := by
    simp [v', Function.update_of_ne hij]
  have hv'_j : v' j = y := by
    simp [v']
  have hv'_other : ∀ k ∈ (Finset.univ.erase j).erase i, v' k = v k := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [v', Function.update_of_ne hkj, Function.update_of_ne hki]
  have hsum1 : (∑ k : Fin n, v' k) = ∑ k : Fin n, v k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase _ v (Finset.mem_univ j),
        ← Finset.add_sum_erase _ v hi_mem]
    rw [hv'_j, hv'_i, Finset.sum_congr rfl fun k hk => hv'_other k hk]
    linarith
  have hsum2 : (∑ k : Fin n, (v' k) ^ 2) - (∑ k : Fin n, (v k) ^ 2) =
      (x ^ 2 + y ^ 2) - ((v i) ^ 2 + (v j) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase _ (fun k => (v k) ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun k => (v k) ^ 2) hi_mem]
    rw [hv'_j, hv'_i, Finset.sum_congr rfl fun k hk => by rw [hv'_other k hk]]
    ring
  have hprod : (∏ k : Fin n, v' k) - (∏ k : Fin n, v k) = Pij * (x * y - v i * v j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ hi_mem,
        ← Finset.mul_prod_erase _ v (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ v hi_mem]
    rw [hv'_j, hv'_i, Finset.prod_congr rfl fun k hk => hv'_other k hk]
    ring
  unfold hScalar
  have hdiff :
      qConst n * (∑ k, (v' k) ^ 2) - 2 * (1 + qConst n) * (∑ k, v' k) + 2 * (∏ k, v' k) +
          qConst n * (1 + qConst n) ^ 2 -
        (qConst n * (∑ k, (v k) ^ 2) - 2 * (1 + qConst n) * (∑ k, v k) + 2 * (∏ k, v k) +
          qConst n * (1 + qConst n) ^ 2) =
      qConst n * ((∑ k, (v' k) ^ 2) - (∑ k, (v k) ^ 2)) +
        2 * ((∏ k, v' k) - (∏ k, v k)) := by
    rw [hsum1]; ring
  rw [hdiff, hsum2, hprod]
  have hsum_sq : (x + y) ^ 2 = (v i + v j) ^ 2 := by rw [hsum]
  have h1 : x ^ 2 + y ^ 2 - ((v i) ^ 2 + (v j) ^ 2) =
      ((x - y) ^ 2 - (v i - v j) ^ 2) / 2 := by linarith
  have h2 : x * y - v i * v j = -((x - y) ^ 2 - (v i - v j) ^ 2) / 4 := by linarith
  rw [h1, h2]
  ring

/-- Strict Bernoulli inequality for exponent `m ≥ 2` and `a > 0`. -/
private lemma bernoulli_strict {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) :
    1 + (m : ℝ) * (a - 1) < a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_ofNat]
    have hsq : 0 < (a - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  | succ k ih =>
    have hprev : 1 + ((2 + k : ℕ) : ℝ) * (a - 1) < a ^ (2 + k) := ih (by omega)
    have hstep : a ^ (2 + (k + 1)) = a ^ (2 + k) * a := by
      rw [← add_assoc, pow_succ]
    rw [hstep]
    have hmul : (1 + ((2 + k : ℕ) : ℝ) * (a - 1)) * a < a ^ (2 + k) * a :=
      mul_lt_mul_of_pos_right hprev ha
    have hpos : (0 : ℝ) < ((2 + k : ℕ) : ℝ) := by positivity
    have hsq : 0 < (a - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hcast : ((2 + (k + 1) : ℕ) : ℝ) = ((2 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

/-- Non-strict Bernoulli inequality for `a ≥ 0` and any `m : ℕ`. -/
private lemma bernoulli_ge {m : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    1 + (m : ℝ) * (a - 1) ≤ a ^ m := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) m
  simpa [add_sub_cancel] using h

/-- Case 2b: `n - 1` entries equal `a > 0` and one entry equals `z > 0`. -/
private lemma hScalar_almost_const {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    {i₀ : Fin n} {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hz_eq : v i₀ = z) (ha_eq : ∀ i ≠ i₀, v i = a) :
    qConst n * (qConst n * a + z - 1 - qConst n) ^ 2 ≤ hScalar v := by
  have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
  have hcard_nat : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = (qConst n) ^ 2 := by
    rw [hcard_nat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hq2]
  have hsum2 : (∑ i : Fin n, (v i) ^ 2) = z ^ 2 + (qConst n) ^ 2 * a ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hz_eq]
    rw [Finset.sum_congr rfl fun i hi => by rw [ha_eq i (Finset.mem_erase.mp hi).1]]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum1 : (∑ i : Fin n, v i) = z + (qConst n) ^ 2 * a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hz_eq]
    rw [Finset.sum_congr rfl fun i hi => ha_eq i (Finset.mem_erase.mp hi).1]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hprod : (∏ i : Fin n, v i) = z * a ^ (n - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hz_eq]
    rw [Finset.prod_congr rfl fun i hi => ha_eq i (Finset.mem_erase.mp hi).1]
    rw [Finset.prod_const, hcard_nat]
  have hbern : 1 + (qConst n) ^ 2 * (a - 1) ≤ a ^ (n - 1) := by
    have h := bernoulli_ge (m := n - 1) (le_of_lt ha)
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← hq2] at h
  unfold hScalar
  rw [hsum2, hsum1, hprod]
  nlinarith

/-- Any global minimizer of `h` on `[0, ∞)^n` with all entries positive has at least `n - 1`
equal entries. -/
private lemma minimizer_almost_const {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw_pos : ∀ i, 0 < w i)
    (hmin : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → hScalar w ≤ hScalar u) :
    ∃ i₀ : Fin n, ∃ a : ℝ, 0 < a ∧ ∀ i ≠ i₀, w i = a := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set P := ∏ k : Fin n, w k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ => hw_pos k
  have hq_pos : 0 < qConst n := qConst_pos hn
  have hP_eq : ∀ {i j : Fin n}, i ≠ j →
      (∏ k ∈ (Finset.univ.erase j).erase i, w k) * (w i * w j) = P := by
    intro i j hij
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    dsimp [P]
    rw [← Finset.mul_prod_erase _ w (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ w hi_mem]
    ring
  -- Step 1: For all i ≠ j, Pij ≤ q, i.e., P / q ≤ w i * w j.
  have hle_q : ∀ {i j : Fin n}, i ≠ j →
      (∏ k ∈ (Finset.univ.erase j).erase i, w k) ≤ qConst n := by
    intro i j hij
    let u := Function.update (Function.update w i (w i + w j)) j 0
    have hu_nn : ∀ k, 0 ≤ u k := by
      intro k
      by_cases hkj : k = j
      · rw [hkj]; simp [u]
      · by_cases hki : k = i
        · rw [hki]; simp [u, Function.update_of_ne hij]; linarith [hw_pos i, hw_pos j]
        · simp [u, Function.update_of_ne hkj, Function.update_of_ne hki, le_of_lt (hw_pos k)]
    have hdiff := hScalar_update_two w hij (w i + w j) 0 (by ring)
    have h0 : 0 ≤ hScalar u - hScalar w := sub_nonneg.mpr (hmin u hu_nn)
    rw [hdiff] at h0
    have hsq : ((w i + w j - 0) ^ 2 - (w i - w j) ^ 2) = 4 * (w i * w j) := by ring
    rw [hsq] at h0
    have hwij : 0 < w i * w j := mul_pos (hw_pos i) (hw_pos j)
    nlinarith
  -- Step 2: For all i ≠ j with w i ≠ w j, Pij ≥ q, hence Pij = q.
  have heq_q : ∀ {i j : Fin n}, i ≠ j → w i ≠ w j →
      (∏ k ∈ (Finset.univ.erase j).erase i, w k) = qConst n := by
    intro i j hij hne
    let m := (w i + w j) / 2
    let u := Function.update (Function.update w i m) j m
    have hu_nn : ∀ k, 0 ≤ u k := by
      intro k
      by_cases hkj : k = j
      · rw [hkj]; simp [u, m]; linarith [hw_pos i, hw_pos j]
      · by_cases hki : k = i
        · rw [hki]; simp [u, Function.update_of_ne hij, m]; linarith [hw_pos i, hw_pos j]
        · simp [u, Function.update_of_ne hkj, Function.update_of_ne hki, le_of_lt (hw_pos k)]
    have hdiff := hScalar_update_two w hij m m (by ring)
    have h0 : 0 ≤ hScalar u - hScalar w := sub_nonneg.mpr (hmin u hu_nn)
    rw [hdiff] at h0
    have hsq : 0 < (w i - w j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hge : qConst n ≤ ∏ k ∈ (Finset.univ.erase j).erase i, w k := by
      have h0' : 0 ≤ (qConst n - ∏ k ∈ (Finset.univ.erase j).erase i, w k) / 2 *
          (-(w i - w j) ^ 2) := by simpa using h0
      nlinarith
    exact le_antisymm (hle_q hij) hge
  -- Step 3: Pick i₀ minimizing w.
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  by_cases hall : ∀ j : Fin n, w j = w i₀
  · exact ⟨i₀, w i₀, hw_pos i₀, fun j _ => hall j⟩
  · push Not at hall
    obtain ⟨i₁, hi₁_ne⟩ := hall
    have hi₁_ne_i₀ : i₁ ≠ i₀ := fun h => hi₁_ne (by rw [h])
    have hi₁_gt : w i₀ < w i₁ :=
      lt_of_le_of_ne (hi₀_min i₁ (Finset.mem_univ i₁)) (Ne.symm hi₁_ne)
    have hprod_i₀i₁ : qConst n * (w i₀ * w i₁) = P := by
      have := hP_eq hi₁_ne_i₀.symm
      rw [heq_q hi₁_ne_i₀.symm (ne_of_lt hi₁_gt)] at this
      exact this
    refine ⟨i₀, w i₁, hw_pos i₁, fun j hj => ?_⟩
    have hj_ne_val : w j ≠ w i₀ := by
      intro hjeq
      have hle := hle_q hj
      have hPj := hP_eq hj
      have hmul : (∏ k ∈ (Finset.univ.erase i₀).erase j, w k) * (w j * w i₀) ≤
          qConst n * (w j * w i₀) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos (hw_pos j) (hw_pos i₀)))
      rw [hPj, ← hprod_i₀i₁, hjeq] at hmul
      have hlt : qConst n * (w i₀ * w i₀) < qConst n * (w i₀ * w i₁) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hi₁_gt (hw_pos i₀)) hq_pos
      linarith
    have hprod_i₀j : qConst n * (w i₀ * w j) = P := by
      have := hP_eq hj.symm
      rw [heq_q hj.symm (Ne.symm hj_ne_val)] at this
      exact this
    have hcancel : qConst n * w i₀ * w j = qConst n * w i₀ * w i₁ := by linarith
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hq_pos (hw_pos i₀))) hcancel

/-- Coercivity bound: `h(v) > 0` whenever some component is sufficiently large. -/
private lemma hScalar_pos_of_large {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → (∃ i, R < v i) → 0 < hScalar v := by
  have hq_pos : 0 < qConst n := qConst_pos hn
  have hq_ge : 1 ≤ qConst n := qConst_ge_one hn
  -- For each i, q * t^2 - 2*(1+q)*t ≥ -(1+q)^2 / q.
  -- Choose R large enough that q*R^2 - 2*(1+q)*R > n * (1+q)^2 / q.
  set B : ℝ := ((n : ℝ) + 1) * (1 + qConst n) ^ 2 / qConst n
  set R : ℝ := max 1 (2 * (1 + qConst n) / qConst n + Real.sqrt (B / qConst n) + 1)
  refine ⟨R, le_max_left _ _, fun v hv ⟨i₀, hi₀⟩ => ?_⟩
  have hterm_lb : ∀ i : Fin n,
      -(1 + qConst n) ^ 2 / qConst n ≤ qConst n * (v i) ^ 2 - 2 * (1 + qConst n) * v i := by
    intro i
    have hsq : 0 ≤ (qConst n * v i - (1 + qConst n)) ^ 2 := sq_nonneg _
    have : (qConst n * v i - (1 + qConst n)) ^ 2 / qConst n =
        qConst n * (v i) ^ 2 - 2 * (1 + qConst n) * v i + (1 + qConst n) ^ 2 / qConst n := by
      field_simp [ne_of_gt hq_pos]; ring
    have hdiv : 0 ≤ (qConst n * v i - (1 + qConst n)) ^ 2 / qConst n :=
      div_nonneg hsq (le_of_lt hq_pos)
    rw [neg_div]
    linarith
  have hi₀_big : B < qConst n * (v i₀) ^ 2 - 2 * (1 + qConst n) * v i₀ := by
    have hR2 : 2 * (1 + qConst n) / qConst n + Real.sqrt (B / qConst n) + 1 ≤ R := le_max_right _ _
    have hv_gt : 2 * (1 + qConst n) / qConst n + Real.sqrt (B / qConst n) + 1 < v i₀ :=
      lt_of_le_of_lt hR2 hi₀
    have hB_nn : 0 ≤ B / qConst n := by positivity
    have h1 : 2 * (1 + qConst n) / qConst n < v i₀ := by
      have := Real.sqrt_nonneg (B / qConst n); linarith
    have h2 : Real.sqrt (B / qConst n) < v i₀ - 2 * (1 + qConst n) / qConst n := by linarith
    have h3 : B / qConst n < (v i₀ - 2 * (1 + qConst n) / qConst n) ^ 2 := by
      calc B / qConst n = (Real.sqrt (B / qConst n)) ^ 2 := (Real.sq_sqrt hB_nn).symm
        _ < (v i₀ - 2 * (1 + qConst n) / qConst n) ^ 2 :=
          pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
    have h4 : (v i₀ - 2 * (1 + qConst n) / qConst n) ^ 2 ≤
        v i₀ * (v i₀ - 2 * (1 + qConst n) / qConst n) := by
      have : 0 ≤ 2 * (1 + qConst n) / qConst n := by positivity
      nlinarith
    have h5 : B / qConst n < v i₀ * (v i₀ - 2 * (1 + qConst n) / qConst n) :=
      lt_of_lt_of_le h3 h4
    have h6 : B < qConst n * (v i₀ * (v i₀ - 2 * (1 + qConst n) / qConst n)) := by
      rwa [div_lt_iff₀ hq_pos, mul_comm] at h5
    have h7 : qConst n * (v i₀ * (v i₀ - 2 * (1 + qConst n) / qConst n)) =
        qConst n * (v i₀) ^ 2 - 2 * (1 + qConst n) * v i₀ := by
      field_simp [ne_of_gt hq_pos]
    linarith
  have hprod_nn : 0 ≤ ∏ i : Fin n, v i := Finset.prod_nonneg fun i _ => hv i
  have hsum_split :
      qConst n * (∑ i, (v i) ^ 2) - 2 * (1 + qConst n) * (∑ i, v i) =
      ∑ i : Fin n, (qConst n * (v i) ^ 2 - 2 * (1 + qConst n) * v i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum_lb :
      B - (n : ℝ) * ((1 + qConst n) ^ 2 / qConst n) <
      ∑ i : Fin n, (qConst n * (v i) ^ 2 - 2 * (1 + qConst n) * v i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase :
        ∑ i ∈ Finset.univ.erase i₀, (-(1 + qConst n) ^ 2 / qConst n) ≤
        ∑ i ∈ Finset.univ.erase i₀, (qConst n * (v i) ^ 2 - 2 * (1 + qConst n) * v i) :=
      Finset.sum_le_sum fun i _ => hterm_lb i
    rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at herase
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hpos_c : 0 ≤ (1 + qConst n) ^ 2 / qConst n := by positivity
    have hneg : -((n : ℝ) * ((1 + qConst n) ^ 2 / qConst n)) ≤
        ((n - 1 : ℕ) : ℝ) * (-(1 + qConst n) ^ 2 / qConst n) := by
      have : -(1 + qConst n) ^ 2 / qConst n = -((1 + qConst n) ^ 2 / qConst n) := by ring
      rw [this]
      nlinarith
    linarith
  have hB_eq : B - (n : ℝ) * ((1 + qConst n) ^ 2 / qConst n) = (1 + qConst n) ^ 2 / qConst n := by
    dsimp [B]; ring
  unfold hScalar
  rw [hsum_split]
  have hpos1 : 0 < (1 + qConst n) ^ 2 / qConst n := by positivity
  have hpos2 : 0 < qConst n * (1 + qConst n) ^ 2 := by positivity
  linarith

/-- Continuity of `hScalar`. -/
private lemma continuous_hScalar {n : ℕ} : Continuous (hScalar (n := n)) := by
  unfold hScalar
  fun_prop

/-! ### Main results of Section 2.1 (Lemma 2.1) -/

/-- **Lemma 2.1** (Paper: Lemma `scalar`): For all `n ≥ 2` and `v ∈ [0, ∞)^n`, `h(v) ≥ 0`. -/
theorem lemma_2_1 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ hScalar v := by
  obtain ⟨R, hR1, hR_large⟩ := hScalar_pos_of_large hn
  -- Take a minimizer of hScalar on the compact box [0, R]^n.
  let box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) R)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_ne : box.Nonempty := ⟨fun _ => 1, fun _ _ => ⟨zero_le_one, hR1⟩⟩
  obtain ⟨w, hw_mem, hw_min_box⟩ := hbox_compact.exists_isMinOn hbox_ne continuous_hScalar.continuousOn
  have hw_nn : ∀ i, 0 ≤ w i := fun i => (hw_mem i (Set.mem_univ i)).1
  have hw_le_zero : hScalar w ≤ 0 := by
    have h1_mem : (fun _ : Fin n => (1 : ℝ)) ∈ box := fun _ _ => ⟨zero_le_one, hR1⟩
    calc hScalar w ≤ hScalar (fun _ => 1) := hw_min_box h1_mem
      _ = 0 := hScalar_ones hn
  -- w is actually a global minimizer on [0, ∞)^n.
  have hw_global : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → hScalar w ≤ hScalar u := by
    intro u hu
    by_cases hu_box : u ∈ box
    · exact hw_min_box hu_box
    · have hex : ∃ i, R < u i := by
        by_contra h
        push Not at h
        exact hu_box fun i _ => ⟨hu i, h i⟩
      exact le_of_lt (lt_of_le_of_lt hw_le_zero (hR_large u hu hex))
  -- Show 0 ≤ hScalar w, then conclude 0 ≤ hScalar v.
  have hw_ge_zero : 0 ≤ hScalar w := by
    by_cases hzero : ∃ i₀, w i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      rw [hScalar_of_zero hn w hi₀]
      exact mul_nonneg (le_of_lt (qConst_pos hn)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · push Not at hzero
      have hw_pos : ∀ i, 0 < w i := fun i => lt_of_le_of_ne (hw_nn i) (Ne.symm (hzero i))
      obtain ⟨i₀, a, ha, ha_eq⟩ := minimizer_almost_const hn w hw_pos hw_global
      have hlb := hScalar_almost_const hn w ha (hw_pos i₀) rfl ha_eq
      exact le_trans (mul_nonneg (le_of_lt (qConst_pos hn)) (sq_nonneg _)) hlb
  exact le_trans hw_ge_zero (hw_global v hv)

/-- **Lemma 2.1 (equality case for `n ≥ 3`)**: `h(v) = 0` iff `v = (1,…,1)` or `v` is a
permutation of `(s,…,s,0)` with `s = 1 + 1/q`. -/
theorem lemma_2_1_eq_iff {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    hScalar v = 0 ↔
      (∀ i, v i = 1) ∨
      (∃ i₀ : Fin n, v i₀ = 0 ∧ ∀ i ≠ i₀, v i = 1 + 1 / qConst n) := by
  have hn2 : 2 ≤ n := by omega
  have hq_pos : 0 < qConst n := qConst_pos hn2
  constructor
  · intro hv0
    by_cases hzero : ∃ i₀, v i₀ = 0
    · right
      obtain ⟨i₀, hi₀⟩ := hzero
      refine ⟨i₀, hi₀, ?_⟩
      rw [hScalar_of_zero hn2 v hi₀] at hv0
      have hsum0 : ∑ i ∈ Finset.univ.erase i₀, (v i - (1 + 1 / qConst n)) ^ 2 = 0 :=
        (mul_eq_zero.mp hv0).resolve_left (ne_of_gt hq_pos)
      intro i hi
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      linarith [sq_eq_zero_iff.mp hsq0]
    · left
      push Not at hzero
      have hv_pos : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hv i) (Ne.symm (hzero i))
      -- Since h(v) = 0 ≤ h(u) for all u ∈ [0, ∞)^n, v is a global minimizer!
      have hv_min : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → hScalar v ≤ hScalar u := by
        intro u hu
        rw [hv0]
        exact lemma_2_1 hn2 u hu
      obtain ⟨i₀, a, ha, ha_eq⟩ := minimizer_almost_const hn2 v hv_pos hv_min
      set z := v i₀
      have hz : 0 < z := hv_pos i₀
      have ha1 : a = 1 := by
        by_contra hane
        have hq2 : (qConst n) ^ 2 = (n : ℝ) - 1 := qConst_sq (by omega)
        have hcard_nat : (Finset.univ.erase i₀).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hcard : ((Finset.univ.erase i₀).card : ℝ) = (qConst n) ^ 2 := by
          rw [hcard_nat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hq2]
        have hsum2 : (∑ i : Fin n, (v i) ^ 2) = z ^ 2 + (qConst n) ^ 2 * a ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          rw [Finset.sum_congr rfl fun i hi => by rw [ha_eq i (Finset.mem_erase.mp hi).1]]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have hsum1 : (∑ i : Fin n, v i) = z + (qConst n) ^ 2 * a := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          rw [Finset.sum_congr rfl fun i hi => ha_eq i (Finset.mem_erase.mp hi).1]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have hprod : (∏ i : Fin n, v i) = z * a ^ (n - 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          rw [Finset.prod_congr rfl fun i hi => ha_eq i (Finset.mem_erase.mp hi).1]
          rw [Finset.prod_const, hcard_nat]
        have hstrict := bernoulli_strict (m := n - 1) (by omega) ha hane
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← hq2] at hstrict
        unfold hScalar at hv0
        rw [hsum2, hsum1, hprod] at hv0
        have hsq_nn : 0 ≤ qConst n * (qConst n * a + z - 1 - qConst n) ^ 2 := by positivity
        nlinarith
      have hlb := hScalar_almost_const hn2 v ha hz rfl ha_eq
      rw [hv0, ha1] at hlb
      have hsq0 : (qConst n * 1 + z - 1 - qConst n) ^ 2 = 0 := by
        have hnn : 0 ≤ (qConst n * 1 + z - 1 - qConst n) ^ 2 := sq_nonneg _
        nlinarith
      have hz1 : z = 1 := by linarith [sq_eq_zero_iff.mp hsq0]
      intro i
      by_cases hi : i = i₀
      · subst hi; exact hz1
      · rw [ha_eq i hi, ha1]
  · rintro (hall | ⟨i₀, hi₀, hother⟩)
    · convert hScalar_ones hn2 using 1
      congr 1; ext i; exact hall i
    · rw [hScalar_of_zero hn2 v hi₀]
      have : ∑ i ∈ Finset.univ.erase i₀, (v i - (1 + 1 / qConst n)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hother i (Finset.mem_erase.mp hi).1, sub_self, zero_pow two_ne_zero]
      rw [this, mul_zero]

end Rigidity
