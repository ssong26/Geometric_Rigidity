import Rigidity.Defs
import Rigidity.NullLagrangian
import Rigidity.Theorem1_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open scoped Matrix BigOperators Topology ContDiff Convolution RealInnerProductSpace
open MeasureTheory Filter

namespace Rigidity

/-! ### Helper 1: Rank-1 perturbation of determinant is affine -/

/-- For any matrix `F` and vectors `a, m`, `t ↦ det(F + t • (a ⊗ m))` is affine in `t`. -/
lemma det_add_smul_vecMulVec_affine {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (a m : Fin n → ℝ) :
    ∃ c₀ c₁ : ℝ, ∀ t : ℝ, (F + t • Matrix.vecMulVec a m).det = c₀ + c₁ * t := by
  let coeff : Finset (Fin n) → ℝ := fun S =>
    ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i ∈ S, (a i * m (σ i))) *
        (∏ i ∈ Finset.univ \ S, F i (σ i))
  have hexp : ∀ t : ℝ,
      (F + t • Matrix.vecMulVec a m).det =
      ∑ S : Finset (Fin n), coeff S * t ^ S.card := by
    intro t
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (F i (σ i) + t * (a i * m (σ i)))) =
        ∑ S : Finset (Fin n), (∏ i ∈ S, (a i * m (σ i))) * (∏ i ∈ Finset.univ \ S, F i (σ i)) * t ^ S.card := by
      intro σ
      have h1 := Finset.prod_add (fun i : Fin n => t * (a i * m (σ i))) (fun i : Fin n => F i (σ i)) Finset.univ
      have hcomm : (∏ i : Fin n, (F i (σ i) + t * (a i * m (σ i)))) =
          ∏ i : Fin n, (t * (a i * m (σ i)) + F i (σ i)) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, h1]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [coeff]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  -- For any S with S.card ≥ 2, coeff S = 0 by swapping two elements of S
  have hvanish : ∀ S : Finset (Fin n), 2 ≤ S.card → coeff S = 0 := by
    intro S hS
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let sw : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
    let G : Equiv.Perm (Fin n) → ℝ := fun σ =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i ∈ S, (a i * m (σ i))) *
        (∏ i ∈ Finset.univ \ S, F i (σ i))
    have hneg : ∀ σ : Equiv.Perm (Fin n), G (σ * sw) = -G σ := by
      intro σ
      dsimp only [G]
      have hsign : ((Equiv.Perm.sign (σ * sw) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap hne]; simp
      have hnotS : ∏ i ∈ Finset.univ \ S, F i ((σ * sw) i) = ∏ i ∈ Finset.univ \ S, F i (σ i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi_not : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have h1 : i ≠ i₁ := fun h => hi_not (h ▸ hi₁)
        have h2 : i ≠ i₂ := fun h => hi_not (h ▸ hi₂)
        simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hinS : ∏ i ∈ S, (a i * m ((σ * sw) i)) = ∏ i ∈ S, (a i * m (σ i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun i _ => sw i) ?_ ?_ ?_ ?_
        · intro i hi
          by_cases h1 : i = i₁
          · subst h1; simpa [sw] using hi₂
          · by_cases h2 : i = i₂
            · subst h2; simpa [sw] using hi₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hi
        · intro i _ j _ h; exact sw.injective h
        · intro j hj
          refine ⟨sw j, ?_, by simp [sw]⟩
          by_cases h1 : j = i₁
          · subst h1; simpa [sw] using hi₂
          · by_cases h2 : j = i₂
            · subst h2; simpa [sw] using hi₁
            · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
        · intro i _; rfl
      rw [hsign, hnotS, hinS]
      ring
    have hsum_eq : ∑ σ : Equiv.Perm (Fin n), G (σ * sw) = ∑ σ : Equiv.Perm (Fin n), G σ :=
      Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun _ => rfl
    have hsum_neg : ∑ σ : Equiv.Perm (Fin n), G (σ * sw) = -∑ σ : Equiv.Perm (Fin n), G σ := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    change ∑ σ : Equiv.Perm (Fin n), G σ = 0
    linarith
  refine ⟨coeff ∅, ∑ i : Fin n, coeff {i}, fun t => ?_⟩
  rw [hexp t]
  -- Split sum over S into S.card = 0, S.card = 1, S.card ≥ 2
  have hsplit :
      ∑ S : Finset (Fin n), coeff S * t ^ S.card =
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1)), coeff S * t ^ S.card := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S _ hnot
    have hge : 2 ≤ S.card := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      omega
    rw [hvanish S hge, zero_mul]
  rw [hsplit]
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1) =
      insert ∅ (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
      · left; exact Finset.card_eq_zero.mp h0
      · right; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; exact ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  rw [hfilt, Finset.sum_insert (by simp)]
  rw [Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
  simp only [Finset.card_empty, pow_zero, mul_one, Finset.card_singleton, pow_one, Finset.sum_mul]

/-- If `det(F + (1-λ) a⊗m) > 0` and `det(F - λ a⊗m) > 0`, then `det(F + t a⊗m)` has a
uniform positive lower bound on `[-λ, 1-λ]`. -/
lemma det_rank_one_pos_on_Icc {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (a m : Fin n → ℝ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hP : 0 < (F + (1 - lam) • Matrix.vecMulVec a m).det)
    (hQ : 0 < (F - lam • Matrix.vecMulVec a m).det) :
    ∃ c > 0, ∀ t ∈ Set.Icc (-lam) (1 - lam), c ≤ (F + t • Matrix.vecMulVec a m).det := by
  obtain ⟨c₀, c₁, haff⟩ := det_add_smul_vecMulVec_affine F a m
  refine ⟨min (F + (1 - lam) • Matrix.vecMulVec a m).det (F - lam • Matrix.vecMulVec a m).det,
    lt_min hP hQ, fun t ⟨ht1, ht2⟩ => ?_⟩
  have hQ' : (F - lam • Matrix.vecMulVec a m).det = c₀ + c₁ * (-lam) := by
    have := haff (-lam)
    simpa [sub_eq_add_neg, neg_smul] using this
  have hP' : (F + (1 - lam) • Matrix.vecMulVec a m).det = c₀ + c₁ * (1 - lam) := haff (1 - lam)
  rw [haff t, hP', hQ']
  have hα : 0 ≤ t + lam := by linarith
  have hβ : 0 ≤ (1 - lam) - t := by linarith
  have hconv : c₀ + c₁ * t = (t + lam) * (c₀ + c₁ * (1 - lam)) + ((1 - lam) - t) * (c₀ + c₁ * (-lam)) := by
    ring
  rw [hconv]
  have h1 : min (c₀ + c₁ * (1 - lam)) (c₀ + c₁ * (-lam)) ≤ c₀ + c₁ * (1 - lam) := min_le_left _ _
  have h2 : min (c₀ + c₁ * (1 - lam)) (c₀ + c₁ * (-lam)) ≤ c₀ + c₁ * (-lam) := min_le_right _ _
  nlinarith

/-! ### Helper 2: Smooth 1-periodic profile `H : ℝ → ℝ` -/

private lemma measurable_fract_aux : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun t : ℝ => (⌊t⌋ : ℝ)) :=
    (measurable_from_top.comp (Monotone.measurable (fun _ _ h => Int.floor_mono h)))
  exact measurable_id.sub hfl

/-- Smooth 1-periodic function `H : ℝ → ℝ` whose derivative lies in `[-λ, 1-λ]`,
equals `1-λ` on `(δ, λ-δ) + ℤ`, and equals `-λ` on `(λ+δ, 1-δ) + ℤ`, with `|H| ≤ 1`. -/
lemma exists_periodic_profile {lam δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < min lam (1 - lam) / 4) :
    ∃ H : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) H ∧
      (∀ t, |H t| ≤ 1) ∧
      (∀ t, -lam ≤ deriv H t ∧ deriv H t ≤ 1 - lam) ∧
      (∀ t, Int.fract t ∈ Set.Ioo δ (lam - δ) → deriv H t = 1 - lam) ∧
      (∀ t, Int.fract t ∈ Set.Ioo (lam + δ) (1 - δ) → deriv H t = -lam) := by
  have hδ_lam : 4 * δ < lam := by linarith [min_le_left lam (1 - lam)]
  have hδ_1lam : 4 * δ < 1 - lam := by linarith [min_le_right lam (1 - lam)]
  -- Step function g₀
  let g₀ : ℝ → ℝ := fun t => if Int.fract t < lam then 1 - lam else -lam
  have hg₀_per : Function.Periodic g₀ 1 := fun t => by simp [g₀, Int.fract_add_one]
  have hg₀_meas : Measurable g₀ :=
    Measurable.ite (measurableSet_lt measurable_fract_aux measurable_const) measurable_const measurable_const
  have hg₀_bounds : ∀ t, -lam ≤ g₀ t ∧ g₀ t ≤ 1 - lam := fun t => by
    dsimp only [g₀]; split_ifs <;> constructor <;> linarith
  have hg₀_norm : ∀ t, ‖g₀ t‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_le]
    have ⟨h1, h2⟩ := hg₀_bounds t
    constructor <;> linarith
  have hg₀_loc : LocallyIntegrable g₀ volume := by
    intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Metric.ball x 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    exact h1.mono' hg₀_meas.aestronglyMeasurable.restrict (Eventually.of_forall hg₀_norm)
  -- Normed smooth bump of radius δ
  let ρ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let g : ℝ → ℝ := (ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed) hg₀_loc
  have hg_per : Function.Periodic g 1 := by
    intro t
    change ∫ s, ρ.normed volume s * g₀ (t + 1 - s) = ∫ s, ρ.normed volume s * g₀ (t - s)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have hsub : t + 1 - s = (t - s) + 1 := by ring
    rw [hsub, hg₀_per (t - s)]
  have hg_bounds : ∀ t, -lam ≤ g t ∧ g t ≤ 1 - lam := by
    intro t
    have hnn : ∀ s, 0 ≤ ρ.normed volume s := ρ.nonneg_normed
    have hint1 : ∫ s, ρ.normed volume s = 1 := ρ.integral_normed
    have hint_g : Integrable (fun s => ρ.normed volume s * g₀ (t - s)) volume := by
      refine Integrable.mono' (ρ.integrable_normed (μ := volume)) ?_ (Eventually.of_forall fun s => ?_)
      · exact ((ρ.contDiff_normed (n := 0) (μ := volume)).continuous.aestronglyMeasurable).mul
          (hg₀_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (hnn s)]
        exact mul_le_of_le_one_right (hnn s) (hg₀_norm (t - s))
    constructor
    · calc -lam = ∫ s, ρ.normed volume s * (-lam) := by rw [integral_mul_const, hint1, one_mul]
        _ ≤ ∫ s, ρ.normed volume s * g₀ (t - s) :=
            integral_mono ((ρ.integrable_normed (μ := volume)).mul_const _) hint_g
              fun s => mul_le_mul_of_nonneg_left (hg₀_bounds (t - s)).1 (hnn s)
    · calc ∫ s, ρ.normed volume s * g₀ (t - s)
          ≤ ∫ s, ρ.normed volume s * (1 - lam) :=
            integral_mono hint_g ((ρ.integrable_normed (μ := volume)).mul_const _)
              fun s => mul_le_mul_of_nonneg_left (hg₀_bounds (t - s)).2 (hnn s)
        _ = 1 - lam := by rw [integral_mul_const, hint1, one_mul]
  have hg_P : ∀ t, Int.fract t ∈ Set.Ioo δ (lam - δ) → g t = 1 - lam := by
    intro t ⟨ht1, ht2⟩
    have hper_t : g t = g (Int.fract t) :=
      calc g t = g (Int.fract t + (⌊t⌋ : ℝ) * 1) := by congr 1; linarith [Int.fract_add_floor t]
        _ = g (Int.fract t) := hg_per.int_mul ⌊t⌋ (Int.fract t)
    rw [hper_t]
    have hconst : ∀ s ∈ Metric.ball (Int.fract t) ρ.rOut, g₀ s = 1 - lam := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : 0 ≤ s := by dsimp [ρ] at hs; linarith
      have hs1 : s < lam := by dsimp [ρ] at hs; linarith
      have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs0, lt_trans hs1 hlam1⟩
      simp [g₀, hfr, hs1]
    have hval := ContDiffBump.normed_convolution_eq_right (φ := ρ) (μ := volume) (g := g₀)
      (x₀ := Int.fract t) (fun s hs => by rw [hconst s hs, hconst (Int.fract t) (Metric.mem_ball_self ρ.rOut_pos)])
    rw [hconst (Int.fract t) (Metric.mem_ball_self ρ.rOut_pos)] at hval
    exact hval
  have hg_Q : ∀ t, Int.fract t ∈ Set.Ioo (lam + δ) (1 - δ) → g t = -lam := by
    intro t ⟨ht1, ht2⟩
    have hper_t : g t = g (Int.fract t) :=
      calc g t = g (Int.fract t + (⌊t⌋ : ℝ) * 1) := by congr 1; linarith [Int.fract_add_floor t]
        _ = g (Int.fract t) := hg_per.int_mul ⌊t⌋ (Int.fract t)
    rw [hper_t]
    have hconst : ∀ s ∈ Metric.ball (Int.fract t) ρ.rOut, g₀ s = -lam := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs0 : lam ≤ s := by dsimp [ρ] at hs; linarith
      have hs1 : s < 1 := by dsimp [ρ] at hs; linarith
      have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨le_trans (le_of_lt hlam0) hs0, hs1⟩
      simp [g₀, hfr, not_lt.mpr hs0]
    have hval := ContDiffBump.normed_convolution_eq_right (φ := ρ) (μ := volume) (g := g₀)
      (x₀ := Int.fract t) (fun s hs => by rw [hconst s hs, hconst (Int.fract t) (Metric.mem_ball_self ρ.rOut_pos)])
    rw [hconst (Int.fract t) (Metric.mem_ball_self ρ.rOut_pos)] at hval
    exact hval
  -- Mean value of g over [0, 1] is 0
  have hg_mean : ∫ t in (0 : ℝ)..1, g t = 0 := by
    -- Compute ∫_{0..1} g₀ = 0
    have hg₀_mean : ∫ t in (0 : ℝ)..1, g₀ t = 0 := by
      have hg₀_int : ∀ a b : ℝ, IntervalIntegrable g₀ volume a b := fun a b =>
        (hg₀_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := lam) (c := 1)
        (hg₀_int 0 lam) (hg₀_int lam 1)
      rw [← hsplit]
      have h1 : ∫ t in (0 : ℝ)..lam, g₀ t = lam * (1 - lam) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hlam0)]
        have hcongr : ∫ t in Set.Ioc (0 : ℝ) lam, g₀ t = ∫ _t in Set.Ioc (0 : ℝ) lam, (1 - lam) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne : ({lam} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact measure_singleton lam
          filter_upwards [hne] with t ht hmem
          have ht0 : 0 ≤ t := le_of_lt hmem.1
          have ht1 : t < lam := lt_of_le_of_ne hmem.2 ht
          have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, lt_trans ht1 hlam1⟩
          simp [g₀, hfr, ht1]
        rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_ofReal (le_of_lt hlam0)]
      have h2 : ∫ t in lam..1, g₀ t = (1 - lam) * (-lam) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hlam1)]
        have hcongr : ∫ t in Set.Ioc lam 1, g₀ t = ∫ _t in Set.Ioc lam 1, (-lam) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
          filter_upwards [hne] with t ht hmem
          have ht0 : lam ≤ t := le_of_lt hmem.1
          have ht1 : t < 1 := lt_of_le_of_ne hmem.2 ht
          have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨le_trans (le_of_lt hlam0) ht0, ht1⟩
          simp [g₀, hfr, not_lt.mpr ht0]
        rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
      rw [h1, h2]; ring
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hprod_int : Integrable (Function.uncurry fun t s : ℝ => ρ.normed volume s * g₀ (t - s))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun t s : ℝ => ρ.normed volume s * g₀ (t - s))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
        have hm1 : Measurable (fun p : ℝ × ℝ => ρ.normed volume p.2) :=
          ((ρ.contDiff_normed (n := 0) (μ := volume)).continuous.measurable).comp measurable_snd
        have hm2 : Measurable (fun p : ℝ × ℝ => g₀ (p.1 - p.2)) :=
          hg₀_meas.comp (measurable_fst.sub measurable_snd)
        exact (hm1.mul hm2).aestronglyMeasurable
      rw [integrable_prod_iff hm]
      refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
      · refine (ρ.integrable_normed (μ := volume)).mono'
          (((ρ.contDiff_normed (n := 0) (μ := volume)).continuous.aestronglyMeasurable).mul
            (hg₀_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
          (Eventually.of_forall fun s => ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed s)]
        exact mul_le_of_le_one_right (ρ.nonneg_normed s) (hg₀_norm (t - s))
      · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' ?_ (Eventually.of_forall fun t => ?_)
        · exact hm.norm.integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          calc ∫ s, ‖Function.uncurry (fun t s : ℝ => ρ.normed volume s * g₀ (t - s)) (t, s)‖
              ≤ ∫ s, ρ.normed volume s := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                  (ρ.integrable_normed (μ := volume)) (Eventually.of_forall fun s => ?_)
                dsimp only [Function.uncurry]
                rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed s)]
                exact mul_le_of_le_one_right (ρ.nonneg_normed s) (hg₀_norm (t - s))
            _ = 1 := ρ.integral_normed
    change ∫ t in Set.Ioc (0 : ℝ) 1, ∫ s, ρ.normed volume s * g₀ (t - s) = 0
    rw [integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [integral_const_mul]
    have hshift : ∫ t in Set.Ioc (0 : ℝ) 1, g₀ (t - s) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hsub := intervalIntegral.integral_comp_sub_right g₀ s (a := (0 : ℝ)) (b := 1)
      rw [hsub, zero_sub]
      have hper_int := hg₀_per.intervalIntegral_add_eq (-s) 0
      rw [show -s + 1 = 1 - s by ring, zero_add] at hper_int
      rw [hper_int, hg₀_mean]
    rw [hshift, mul_zero]
    rfl
  -- Define H(t) = ∫_{0..t} g(s) ds
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hH_deriv : ∀ t, HasDerivAt H (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_smooth.continuous.intervalIntegrable 0 t)
      (hg_smooth.continuous.stronglyMeasurableAtFilter _ _) hg_smooth.continuous.continuousAt
  have hH_deriv_eq : deriv H = g := funext fun t => (hH_deriv t).deriv
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hH_deriv t).differentiableAt,
      by rw [hH_deriv_eq]; exact hg_smooth⟩
  have hH_per : Function.Periodic H 1 := by
    intro t
    dsimp only [H]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := t) (c := t + 1)
      (hg_smooth.continuous.intervalIntegrable 0 t) (hg_smooth.continuous.intervalIntegrable t (t + 1))
    rw [← hadd]
    have h1 : ∫ s in t..(t + 1), g s = ∫ s in (0 : ℝ)..1, g s := by
      simpa using hg_per.intervalIntegral_add_eq t 0
    rw [h1, hg_mean, add_zero]
  have hH_bound : ∀ t, |H t| ≤ 1 := by
    intro t
    have hper_t : H t = H (Int.fract t) :=
      calc H t = H (Int.fract t + (⌊t⌋ : ℝ) * 1) := by congr 1; linarith [Int.fract_add_floor t]
        _ = H (Int.fract t) := hH_per.int_mul ⌊t⌋ (Int.fract t)
    rw [hper_t]
    dsimp only [H]
    have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hfr1 : Int.fract t ≤ 1 := le_of_lt (Int.fract_lt_one t)
    have hnorm : ∀ s, ‖g s‖ ≤ 1 := fun s => by
      rw [Real.norm_eq_abs, abs_le]; have ⟨h1, h2⟩ := hg_bounds s; constructor <;> linarith
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (f := g) (a := 0) (b := Int.fract t) (fun s _ => hnorm s)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hfr0, one_mul] at hle
    exact le_trans hle hfr1
  refine ⟨H, hH_smooth, hH_bound, ?_, ?_, ?_⟩
  · intro t; rw [hH_deriv_eq]; exact hg_bounds t
  · intro t ht; rw [hH_deriv_eq]; exact hg_P t ht
  · intro t ht; rw [hH_deriv_eq]; exact hg_Q t ht

/-! ### Helper 3: Orthogonal alignment along a nonzero vector `m` -/

/-- For `m ≠ 0` in `ℝ^n`, there is an orthogonal matrix `Q ∈ O(n)` whose row `0` is
`m / |m|`, so `(Q *ᵥ x) 0 = (m ⬝ᵥ x) / |m|`. -/
lemma exists_orth_align {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℝ) (hm : m ≠ 0) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ x : Fin n → ℝ, (Q.mulVec x) ⟨0, by omega⟩ = (euclidNorm m)⁻¹ * dotProduct m x := by
  have hm_sq_pos : 0 < ∑ i : Fin n, (m i) ^ 2 := by
    have hne : ∃ i, m i ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg (m i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hm_norm_pos : 0 < euclidNorm m := Real.sqrt_pos.mpr hm_sq_pos
  let i₀ : Fin n := ⟨0, by omega⟩
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((euclidNorm m)⁻¹ • m)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖u₀ i‖ ^ 2 = 1 := by
      simp only [u₀, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Finset.mul_sum]
      have hsq : (euclidNorm m) ^ 2 = ∑ i : Fin n, (m i) ^ 2 := Real.sq_sqrt (le_of_lt hm_sq_pos)
      rw [← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hm_norm_pos))]
    rw [hsum, Real.sqrt_one]
  let s : Set (Fin n) := {i₀}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun _ => u₀
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = i₀ := Set.mem_singleton_iff.mp hi
    have hj' : j = i₀ := Set.mem_singleton_iff.mp hj
    subst hi'; subst hj'
    simp [v, real_inner_self_eq_norm_sq, hu₀_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => (b r) c
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i j
    have hdot : (Q * Qᵀ) i j = inner ℝ (b i) (b j) := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdot, hinner, Matrix.one_apply]
  refine ⟨Q, hQ_orth, fun x => ?_⟩
  have hb0 : b i₀ = u₀ := hb i₀ (Set.mem_singleton i₀)
  change ∑ k : Fin n, (b i₀) k * x k = (euclidNorm m)⁻¹ * ∑ k : Fin n, m k * x k
  rw [hb0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [u₀, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Helper 4: 1D periodic interval counting lower bound -/

/-- For an interval `(a, b)` of length `L = b - a > 0`, `c > 0`, and subinterval `(α, β) ⊆ (0, 1)`:
`volume {t ∈ Ioo a b | Int.fract (c * t) ∈ Ioo α β} ≥ (β - α) * (b - a) - 2 / c`. -/
lemma volume_periodic_Ioo_ge {a b c α β : ℝ} (hab : a < b) (hc : 0 < c)
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    ENNReal.ofReal ((β - α) * (b - a) - 2 / c) ≤
      volume { t : ℝ | t ∈ Set.Ioo a b ∧ Int.fract (c * t) ∈ Set.Ioo α β } := by
  let S : Set ℝ := { t : ℝ | t ∈ Set.Ioo a b ∧ Int.fract (c * t) ∈ Set.Ioo α β }
  let k₀ : ℤ := ⌈c * a⌉
  let k₁ : ℤ := ⌊c * b⌋ - 1
  by_cases hle : k₀ ≤ k₁
  · let N : ℕ := (k₁ - k₀ + 1).toNat
    have hN_cast : (N : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) + 1 := by
      have hnn : 0 ≤ k₁ - k₀ + 1 := by omega
      have h1 : ((N : ℤ) : ℝ) = ((k₁ - k₀ + 1 : ℤ) : ℝ) := by
        congr 1; exact Int.toNat_of_nonneg hnn
      push_cast at h1 ⊢
      exact h1
    -- For each j ∈ Fin N, let I_j = Ioo ((k₀ + j + α)/c) ((k₀ + j + β)/c)
    let I : Fin N → Set ℝ := fun j =>
      Set.Ioo (((k₀ + (j : ℕ) : ℝ) + α) / c) (((k₀ + (j : ℕ) : ℝ) + β) / c)
    have hsub : ∀ j : Fin N, I j ⊆ S := by
      intro j t ⟨ht1, ht2⟩
      have hj_lt : (j : ℤ) ≤ k₁ - k₀ := by omega
      have hk₀_ge : c * a ≤ (k₀ : ℝ) := Int.le_ceil (c * a)
      have hk₁_le : (k₁ : ℝ) + 1 ≤ c * b := by
        have h : (⌊c * b⌋ : ℝ) ≤ c * b := Int.floor_le (c * b)
        dsimp [k₁]; push_cast; linarith
      have hct1 : (k₀ + (j : ℕ) : ℝ) + α < c * t := by
        rwa [div_lt_iff₀ hc, mul_comm] at ht1
      have hct2 : c * t < (k₀ + (j : ℕ) : ℝ) + β := by
        rwa [lt_div_iff₀ hc, mul_comm] at ht2
      have hta : a < t := by
        have : c * a < c * t := by
          have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
          linarith
        exact lt_of_mul_lt_mul_left this (le_of_lt hc)
      have htb : t < b := by
        have : c * t < c * b := by
          have hj_le : (k₀ : ℝ) + (j : ℕ) ≤ (k₁ : ℝ) := by
            have : (k₀ + (j : ℤ) : ℤ) ≤ k₁ := by omega
            exact_mod_cast this
          linarith
        exact lt_of_mul_lt_mul_left this (le_of_lt hc)
      have hfl : ⌊c * t⌋ = k₀ + (j : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hfr : Int.fract (c * t) = c * t - ((k₀ : ℝ) + (j : ℕ)) := by
        rw [Int.fract, hfl]; push_cast; ring
      refine ⟨⟨hta, htb⟩, ?_, ?_⟩ <;> rw [hfr] <;> linarith
    have hdisj : Pairwise fun j₁ j₂ => Disjoint (I j₁) (I j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        have : (((k₀ + (j₁ : ℕ) : ℝ) + β) / c) ≤ (((k₀ + (j₂ : ℕ) : ℝ) + α) / c) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
        linarith [ht1.2, ht2.1]
      · have hstep : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
        have : (((k₀ + (j₂ : ℕ) : ℝ) + β) / c) ≤ (((k₀ + (j₁ : ℕ) : ℝ) + α) / c) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
        linarith [ht2.2, ht1.1]
    have hmeas_union : ∑ j : Fin N, volume (I j) ≤ volume S := by
      rw [← measure_biUnion_finset (fun j₁ _ j₂ _ h => hdisj h) (fun j _ => measurableSet_Ioo)]
      exact measure_mono (Set.iUnion₂_subset fun j _ => hsub j)
    have hlen : ∀ j : Fin N, volume (I j) = ENNReal.ofReal ((β - α) / c) := by
      intro j
      rw [Real.volume_Ioo]
      congr 1; ring
    simp_rw [hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmeas_union
    have hN_ge : c * (b - a) - 2 ≤ (N : ℝ) := by
      rw [hN_cast]
      have hceil : (k₀ : ℝ) < c * a + 1 := Int.ceil_lt_add_one (c * a)
      have hfl : c * b - 1 < (⌊c * b⌋ : ℝ) := Int.sub_one_lt_floor (c * b)
      dsimp [k₁]; push_cast; linarith
    have hmul_eq : (N : ENNReal) * ENNReal.ofReal ((β - α) / c) = ENNReal.ofReal ((N : ℝ) * ((β - α) / c)) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    rw [hmul_eq] at hmeas_union
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmeas_union
    have h1 : (β - α) * (b - a) - 2 / c ≤ (β - α) * (b - a) - 2 * (β - α) / c := by
      have hβα1 : β - α ≤ 1 := by linarith
      have hdiv : 2 * (β - α) / c ≤ 2 / c := div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
      linarith
    have h2 : (β - α) * (b - a) - 2 * (β - α) / c = (c * (b - a) - 2) * ((β - α) / c) := by
      field_simp [ne_of_gt hc]
    have h3 : (c * (b - a) - 2) * ((β - α) / c) ≤ (N : ℝ) * ((β - α) / c) :=
      mul_le_mul_of_nonneg_right hN_ge (div_nonneg (by linarith) (le_of_lt hc))
    linarith
  · -- k₁ < k₀ implies c * (b - a) ≤ 2, so (β - α) * (b - a) - 2 / c ≤ 0!
    have hle' : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₀)
    have hceil : (k₀ : ℝ) < c * a + 1 := Int.ceil_lt_add_one (c * a)
    have hfl : c * b - 1 < (⌊c * b⌋ : ℝ) := Int.sub_one_lt_floor (c * b)
    have hsmall : c * (b - a) ≤ 2 := by dsimp [k₁] at hle'; push_cast at hle'; linarith
    have hneg : (β - α) * (b - a) - 2 / c ≤ 0 := by
      have h1 : b - a ≤ 2 / c := (le_div_iff₀ hc).mpr (by linarith)
      have h2 : (β - α) * (b - a) ≤ 1 * (2 / c) :=
        mul_le_mul (by linarith) h1 (by linarith) zero_le_one
      linarith
    rw [ENNReal.ofReal_of_nonpos hneg]
    exact bot_le

/-! ### Helper 5: Inner approximation of bounded open set by finite disjoint dyadic open cubes -/

/-- Dyadic open cube at scale `2^{-d}` and integer lattice point `z : Fin n → ℤ`. -/
private noncomputable def dyadicOpenCube {n : ℕ} (d : ℕ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo ((z i : ℝ) / (2 : ℝ) ^ d) (((z i : ℝ) + 1) / (2 : ℝ) ^ d)

/-- Closed dyadic cube at scale `2^{-d}` and integer lattice point `z : Fin n → ℤ`. -/
private noncomputable def dyadicClosedCube {n : ℕ} (d : ℕ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc ((z i : ℝ) / (2 : ℝ) ^ d) (((z i : ℝ) + 1) / (2 : ℝ) ^ d)

private lemma isOpen_dyadicOpenCube {n : ℕ} (d : ℕ) (z : Fin n → ℤ) :
    IsOpen (dyadicOpenCube d z) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private lemma isCompact_dyadicClosedCube {n : ℕ} (d : ℕ) (z : Fin n → ℤ) :
    IsCompact (dyadicClosedCube d z) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma closure_dyadicOpenCube_subset {n : ℕ} (d : ℕ) (z : Fin n → ℤ) :
    closure (dyadicOpenCube d z) ⊆ dyadicClosedCube d z :=
  closure_minimal (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self)
    (isCompact_dyadicClosedCube d z).isClosed

private lemma dyadicOpenCube_disjoint {n : ℕ} (d : ℕ) {z₁ z₂ : Fin n → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (dyadicOpenCube d z₁) (dyadicOpenCube d z₂) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ z₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := hx1 i (Set.mem_univ i)
  have h2 := hx2 i (Set.mem_univ i)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hstep : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast hlt
    have : ((z₁ i : ℝ) + 1) / (2 : ℝ) ^ d ≤ (z₂ i : ℝ) / (2 : ℝ) ^ d :=
      div_le_div_of_nonneg_right hstep (le_of_lt h2pos)
    linarith [h1.2, h2.1]
  · have hstep : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast hgt
    have : ((z₂ i : ℝ) + 1) / (2 : ℝ) ^ d ≤ (z₁ i : ℝ) / (2 : ℝ) ^ d :=
      div_le_div_of_nonneg_right hstep (le_of_lt h2pos)
    linarith [h2.2, h1.1]

/-- Any bounded open set `U ⊆ ℝ^n` can be approximated from inside by a finite set of dyadic
open cubes at a single scale `2^{-d}` whose closed cubes lie inside `U`. -/
lemma exists_dyadic_cubes_inner {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (𝒞 : Finset (Fin n → ℤ)),
      (∀ z ∈ 𝒞, dyadicClosedCube d z ⊆ U) ∧
      (volume U).toReal - ε ≤ (volume (⋃ z ∈ 𝒞, dyadicOpenCube d z)).toReal := by
  classical
  -- Find M : ℕ such that U ⊆ closedBall 0 M
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : Fin n → ℝ)
  let M : ℕ := Nat.ceil (max R 0) + 1
  have hU_sub : U ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-(M : ℝ)) (M : ℝ) := by
    intro x hx i _
    have hball := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hxi : |x i| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) hball
    have hRM : R ≤ (M : ℝ) := by
      have : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      dsimp [M]; push_cast; linarith [le_max_left R 0]
    rw [abs_le] at hxi
    exact ⟨by linarith, by linarith⟩
  -- For each d : ℕ, the valid dyadic indices z lie in Finset.Icc (-M * 2^d) (M * 2^d)
  let boxZ : ℕ → Finset (Fin n → ℤ) := fun d =>
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ) * (2 : ℤ) ^ d - 1) ((M : ℤ) * (2 : ℤ) ^ d + 1)
  let 𝒞 : ℕ → Finset (Fin n → ℤ) := fun d =>
    (boxZ d).filter fun z => dyadicClosedCube d z ⊆ U
  let W : ℕ → Set (Fin n → ℝ) := fun d => ⋃ z ∈ 𝒞 d, dyadicOpenCube d z
  have hW_sub : ∀ d, W d ⊆ U := fun d =>
    Set.iUnion₂_subset fun z hz =>
      (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self).trans (Finset.mem_filter.mp hz).2
  have hW_meas : ∀ d, MeasurableSet (W d) := fun d =>
    (isOpen_biUnion fun z _ => isOpen_dyadicOpenCube d z).measurableSet
  -- The set of dyadic hyperplane points has measure 0
  let H : Set (Fin n → ℝ) :=
    ⋃ (i : Fin n) (d : ℕ) (k : ℤ), { x : Fin n → ℝ | x i = (k : ℝ) / (2 : ℝ) ^ d }
  have hH_zero : volume H = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun d => measure_iUnion_null fun k => ?_
    cases n with
    | zero => exact i.elim0
    | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
      have hpre : { x : Fin (m + 1) → ℝ | x i = (k : ℝ) / (2 : ℝ) ^ d } =
          e ⁻¹' ({(k : ℝ) / (2 : ℝ) ^ d} ×ˢ Set.univ) := by
        ext x; simp [e, Set.mem_prod]
      rw [hpre, hmp.measure_preimage (by measurability)]
      change (volume.prod volume) ({(k : ℝ) / (2 : ℝ) ^ d} ×ˢ Set.univ) = 0
      rw [Measure.prod_prod, measure_singleton, zero_mul]
  -- For every x ∈ U \ H, x ∈ W d for all sufficiently large d
  have hconv_ae : ∀ᵐ x ∂volume, Tendsto (fun d => (W d).indicator (fun _ => (1 : ℝ)) x) atTop
      (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) := by
    have hH_ae : ∀ᵐ x ∂volume, x ∉ H := by simpa [ae_iff] using hH_zero
    filter_upwards [hH_ae] with x hxH
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
      obtain ⟨d₀, hd₀⟩ := exists_nat_gt (1 / r)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨d₀, fun d hd => ?_⟩)
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have h2d_gt : 1 / r < (2 : ℝ) ^ d := by
        have hd_cast : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hpow : (d : ℝ) < (2 : ℝ) ^ d := by
          have := Nat.lt_two_pow_self (n := d); exact_mod_cast this
        linarith
      have hstep_lt : 1 / (2 : ℝ) ^ d < r := by
        rw [div_lt_iff₀ h2d_pos]
        have := (div_lt_iff₀ hr_pos).mp h2d_gt
        linarith
      let z : Fin n → ℤ := fun i => ⌊x i * (2 : ℝ) ^ d⌋
      have hx_cube : x ∈ dyadicOpenCube d z := by
        intro i _
        have hfl : (z i : ℝ) ≤ x i * (2 : ℝ) ^ d := Int.floor_le _
        have hfl' : x i * (2 : ℝ) ^ d < (z i : ℝ) + 1 := Int.lt_floor_add_one _
        have hne : x i ≠ (z i : ℝ) / (2 : ℝ) ^ d := fun heq =>
          hxH (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨z i, heq⟩⟩⟩)
        constructor
        · exact lt_of_le_of_ne ((div_le_iff₀ h2d_pos).mpr hfl) hne.symm
        · exact (lt_div_iff₀ h2d_pos).mpr hfl'
      have hz_sub : dyadicClosedCube d z ⊆ U := by
        intro y hy
        apply hr_ball
        rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
        intro i
        have hx1 := hx_cube i (Set.mem_univ i)
        have hy1 := hy i (Set.mem_univ i)
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : ((z i : ℝ) + 1) / (2 : ℝ) ^ d - (z i : ℝ) / (2 : ℝ) ^ d = 1 / (2 : ℝ) ^ d := by ring
          linarith [hx1.2, hy1.1]
        · have : ((z i : ℝ) + 1) / (2 : ℝ) ^ d - (z i : ℝ) / (2 : ℝ) ^ d = 1 / (2 : ℝ) ^ d := by ring
          linarith [hx1.1, hy1.2]
      have hz_box : z ∈ boxZ d := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hxM := hU_sub hxU i (Set.mem_univ i)
        have hfl1 : x i * (2 : ℝ) ^ d - 1 < (z i : ℝ) := Int.sub_one_lt_floor _
        have hfl2 : (z i : ℝ) ≤ x i * (2 : ℝ) ^ d := Int.floor_le _
        have h1 : (-(M : ℝ)) * (2 : ℝ) ^ d - 1 < (z i : ℝ) := by nlinarith [hxM.1]
        have h2 : (z i : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ d := by nlinarith [hxM.2]
        constructor
        · have : (-(M : ℤ) * (2 : ℤ) ^ d - 1 : ℤ) ≤ z i := by
            have hlt : ((-(M : ℤ) * (2 : ℤ) ^ d - 1 : ℤ) : ℝ) < (z i : ℝ) := by
              push_cast; linarith
            exact le_of_lt (Int.cast_lt.mp hlt)
          exact this
        · have : z i ≤ (M : ℤ) * (2 : ℤ) ^ d + 1 := by
            have hle : (z i : ℝ) ≤ (((M : ℤ) * (2 : ℤ) ^ d + 1 : ℤ) : ℝ) := by
              push_cast; linarith
            exact Int.cast_le.mp hle
          exact this
      have hxW : x ∈ W d := Set.mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_box, hz_sub⟩, hx_cube⟩
      exact (Set.indicator_of_mem hxW (fun _ => (1 : ℝ))).symm
    · rw [Set.indicator_of_notMem hxU]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun d => ?_)
      exact (Set.indicator_of_notMem (fun h => hxU (hW_sub d h)) (fun _ => (1 : ℝ))).symm
  -- Dominated convergence gives (volume (W d)).toReal → (volume U).toReal
  have hU_fin : volume U < ⊤ := hU_bdd.measure_lt_top
  have hbound_int : Integrable (U.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hU_open.measurableSet).mpr (integrableOn_const (by simp [hU_fin.ne]))
  have hlim := tendsto_integral_of_dominated_convergence (U.indicator (fun _ => (1 : ℝ)))
    (fun d => (aestronglyMeasurable_const.indicator (hW_meas d)))
    hbound_int
    (fun d => Eventually.of_forall fun x => by
      by_cases hx : x ∈ W d
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hW_sub d hx), norm_one]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    hconv_ae
  have hint_W : ∀ d, ∫ x, (W d).indicator (fun _ => (1 : ℝ)) x = (volume (W d)).toReal := fun d => by
    rw [integral_indicator (hW_meas d), setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hint_U : ∫ x, U.indicator (fun _ => (1 : ℝ)) x = (volume U).toReal := by
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
  simp_rw [hint_W, hint_U] at hlim
  obtain ⟨d, hd⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  refine ⟨d, 𝒞 d, fun z hz => (Finset.mem_filter.mp hz).2, ?_⟩
  have hdist := hd d le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-! ### Helper 6: Smooth cutoff `ζ ∈ C_c^∞(U; [0, 1])` equal to 1 on compact `K ⊂ U` -/

lemma exists_smooth_cutoff {n : ℕ} {U K : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hK_compact : IsCompact K) (hKU : K ⊆ U) :
    ∃ ζ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧
      HasCompactSupport ζ ∧
      tsupport ζ ⊆ U ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ K, ζ x = 1) := by
  by_cases hK_empty : K = ∅
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro x hx; rw [hK_empty] at hx; exact hx.elim
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  -- Find r > 0 such that ∀ x ∈ K, closedBall x (3r) ⊆ U
  have hex_r : ∃ r > 0, ∀ x ∈ K, Metric.closedBall x (3 * r) ⊆ U := by
    by_cases hUc : Uᶜ.Nonempty
    · have hcont : Continuous (fun x => Metric.infDist x Uᶜ) := Metric.continuous_infDist_pt Uᶜ
      obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
      have hpos : 0 < Metric.infDist x₀ Uᶜ := by
        rw [← hU_open.isClosed_compl.notMem_iff_infDist_pos hUc]
        exact fun h => h (hKU hx₀K)
      refine ⟨Metric.infDist x₀ Uᶜ / 4, by linarith, fun x hx y hy => ?_⟩
      by_contra hyU
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      have hmin : Metric.infDist x₀ Uᶜ ≤ Metric.infDist x Uᶜ := hx₀_min hx
      rw [Metric.mem_closedBall, dist_comm] at hy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact ⟨1, zero_lt_one, fun _ _ _ _ => by rw [hUc]; trivial⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := hex_r
  have hcthick_iff : ∀ {δ : ℝ}, 0 ≤ δ → ∀ y : Fin n → ℝ,
      y ∈ Metric.cthickening δ K ↔ Metric.infDist y K ≤ δ := by
    intro δ hδ y
    rw [Metric.mem_cthickening_iff, Metric.infDist]
    have hne_top : Metric.infEDist y K ≠ ⊤ := Metric.infEDist_ne_top hK_ne
    constructor
    · intro h
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rwa [ENNReal.toReal_ofReal hδ] at this
    · intro h
      calc Metric.infEDist y K = ENNReal.ofReal (Metric.infEDist y K).toReal := (ENNReal.ofReal_toReal hne_top).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h
  let V : Set (Fin n → ℝ) := Metric.cthickening (2 * r) K
  have hV_compact : IsCompact V := hK_compact.cthickening
  have hV_sub : V ⊆ U := by
    intro y hy
    obtain ⟨x, hxK, hdist⟩ := hK_compact.exists_infDist_eq_dist hK_ne y
    have hle : dist y x ≤ 2 * r := by
      rw [← hdist]
      exact (hcthick_iff (by linarith) y).mp hy
    exact hr_sub x hxK (Metric.mem_closedBall.mpr (by linarith))
  let ρ : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  let indV : (Fin n → ℝ) → ℝ := V.indicator (fun _ => 1)
  let ζ : (Fin n → ℝ) → ℝ := (ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] indV
  have hindV_int : Integrable indV volume :=
    (integrable_indicator_iff hV_compact.isClosed.measurableSet).mpr
      (integrableOn_const (by simp [hV_compact.measure_lt_top.ne]))
  have hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ :=
    (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed) hindV_int.locallyIntegrable
  have hζ_supp : HasCompactSupport ζ :=
    (ρ.hasCompactSupport_normed (μ := volume)).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (HasCompactSupport.of_support_subset_isCompact hV_compact fun x hx => by
        by_contra hnot; exact hx (Set.indicator_of_notMem hnot _))
  have hζ_tsupp : tsupport ζ ⊆ U := by
    have hsub : tsupport ζ ⊆ Metric.cthickening (3 * r) K := by
      refine closure_minimal ?_ hK_compact.cthickening.isClosed
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      change ∫ t, ρ.normed volume t * indV (x - t) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Metric.ball (0 : Fin n → ℝ) r
      · have hxt : x - t ∉ V := by
          intro hmem
          apply hnot
          rw [hcthick_iff (by linarith)]
          have h1 := (hcthick_iff (by linarith) (x - t)).mp hmem
          have h2 : Metric.infDist x K ≤ Metric.infDist (x - t) K + dist x (x - t) :=
            Metric.infDist_le_infDist_add_dist
          rw [dist_self_sub_right] at h2
          rw [Metric.mem_ball, dist_zero_right] at ht
          linarith
        simp [indV, Set.indicator_of_notMem hxt]
      · have hρ0 : ρ.normed volume t = 0 := by
          by_contra hne
          have hmem : t ∈ Function.support (ρ.normed volume) := hne
          rw [ρ.support_normed_eq] at hmem
          exact ht hmem
        simp [hρ0]
    refine hsub.trans fun y hy => ?_
    obtain ⟨x, hxK, hdist⟩ := hK_compact.exists_infDist_eq_dist hK_ne y
    have hle : dist y x ≤ 3 * r := by rw [← hdist]; exact (hcthick_iff (by linarith) y).mp hy
    exact hr_sub x hxK (Metric.mem_closedBall.mpr hle)
  have hζ_bounds : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have hnn : ∀ t, 0 ≤ ρ.normed volume t := ρ.nonneg_normed
    have hint1 : ∫ t, ρ.normed volume t = 1 := ρ.integral_normed
    have hint_g : Integrable (fun t => ρ.normed volume t * indV (x - t)) volume := by
      refine Integrable.mono' (ρ.integrable_normed (μ := volume)) ?_ (Eventually.of_forall fun t => ?_)
      · exact ((ρ.contDiff_normed (n := 0) (μ := volume)).continuous.aestronglyMeasurable).mul
          ((aestronglyMeasurable_const.indicator hV_compact.isClosed.measurableSet).comp_measurable
            (measurable_const.sub measurable_id))
      · rw [norm_mul, Real.norm_of_nonneg (hnn t)]
        have h1 : ‖indV (x - t)‖ ≤ 1 := by
          dsimp only [indV]; by_cases h : x - t ∈ V <;> simp [h]
        exact mul_le_of_le_one_right (hnn t) h1
    constructor
    · exact integral_nonneg fun t => mul_nonneg (hnn t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · calc ∫ t, ρ.normed volume t * indV (x - t)
          ≤ ∫ t, ρ.normed volume t * 1 :=
            integral_mono hint_g ((ρ.integrable_normed (μ := volume)).mul_const 1) fun t => by
              refine mul_le_mul_of_nonneg_left ?_ (hnn t)
              dsimp only [indV]; by_cases h : x - t ∈ V <;> simp [h]
        _ = 1 := by simp [hint1]
  have hζ_one : ∀ x ∈ K, ζ x = 1 := by
    intro x hxK
    have hconst : ∀ y ∈ Metric.ball x ρ.rOut, indV y = 1 := by
      intro y hy
      have hyV : y ∈ V := by
        rw [hcthick_iff (by linarith)]
        have hle : Metric.infDist y K ≤ dist y x := Metric.infDist_le_dist_of_mem hxK
        rw [Metric.mem_ball] at hy
        dsimp [ρ] at hy
        linarith
      exact Set.indicator_of_mem hyV _
    have hval := ContDiffBump.normed_convolution_eq_right (φ := ρ) (μ := volume) (g := indV)
      (x₀ := x) (fun y hy => by rw [hconst y hy, hconst x (Metric.mem_ball_self ρ.rOut_pos)])
    rw [hconst x (Metric.mem_ball_self ρ.rOut_pos)] at hval
    exact hval
  exact ⟨ζ, hζ_smooth, hζ_supp, hζ_tsupp, hζ_bounds, hζ_one⟩

/-! ### Main Theorem of Section 3.1 (Lemma 3.1) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 3.1** (Paper: Lemma `step`): One lamination step. -/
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
      (∀ x ∈ U, 0 < (F + jac φ x).det) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact ha (funext fun i => i.elim0)
  have hU_fin : volume U < ⊤ := hU_bdd.measure_lt_top
  -- Handle U = ∅ or volume U = 0 trivially? Actually general proof handles it too,
  -- let's just choose δ and ε small enough!
  set volU : ℝ := (volume U).toReal
  have hvolU_nn : 0 ≤ volU := ENNReal.toReal_nonneg
  let δ : ℝ := min (min lam (1 - lam) / 8) (η / (8 * (volU + 1)))
  have hδ0 : 0 < δ := by
    have hmin_pos : 0 < min lam (1 - lam) := lt_min hlam0 (sub_pos.mpr hlam1)
    exact lt_min (by linarith) (by positivity)
  have hδ_lt : δ < min lam (1 - lam) / 4 := by
    have h1 : δ ≤ min lam (1 - lam) / 8 := min_le_left _ _
    have hpos : 0 < min lam (1 - lam) := lt_min hlam0 (sub_pos.mpr hlam1)
    linarith
  have hδ_vol : 2 * δ * volU ≤ η / 4 := by
    have h1 : δ ≤ η / (8 * (volU + 1)) := min_le_right _ _
    have h2 : 8 * (volU + 1) > 0 := by positivity
    have h3 : δ * (8 * (volU + 1)) ≤ η := (le_div_iff₀ h2).mp h1
    nlinarith
  obtain ⟨H, hH_smooth, hH_bound, hH_deriv, hH_P, hH_Q⟩ :=
    exists_periodic_profile hlam0 hlam1 hδ0 hδ_lt
  -- Align m with e_0 using orthogonal Q
  obtain ⟨Q, hQ_orth, hQ_row0⟩ := exists_orth_align hn m hm
  have hQ_mul : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ_orth
  have hQ_mul' : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ_orth
  let eQ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Q.mulVec
        invFun := Qᵀ.mulVec
        map_add' := Matrix.mulVec_add Q
        map_smul' := Matrix.mulVec_smul Q
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, hQ_mul']
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, hQ_mul] }
  have heQ_det : |LinearMap.det eQ.toLinearMap| = 1 := by
    have hdet_eq : LinearMap.det eQ.toLinearMap = Q.det := by
      rw [← LinearMap.det_toMatrix' eQ.toLinearMap]
      congr 1
      ext i j
      simp [eQ, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hdet_eq]
    have hsq : Q.det ^ 2 = 1 := by
      have h1 : (Q * Qᵀ).det = 1 := by rw [hQ_mul, Matrix.det_one]
      rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have heQ_vol : ∀ s : Set (Fin n → ℝ), volume (eQ '' s) = volume s := fun s => by
    change volume (eQ.toLinearMap '' s) = volume s
    rw [Measure.addHaar_image_linearMap volume eQ.toLinearMap s, heQ_det, ENNReal.ofReal_one, one_mul]
  have heQ_symm_vol : ∀ s : Set (Fin n → ℝ), volume (eQ.symm '' s) = volume s := fun s => by
    have h1 := heQ_vol (eQ.symm '' s)
    rw [Set.image_image] at h1
    simpa using h1.symm
  -- Inner dyadic approximation of U' = eQ '' U
  let U' : Set (Fin n → ℝ) := eQ '' U
  have hU'_open : IsOpen U' := eQ.toHomeomorph.isOpenMap U hU_open
  have hU'_bdd : Bornology.IsBounded U' := eQ.toContinuousLinearMap.lipschitz.isBounded_image hU_bdd
  obtain ⟨d, 𝒞, h𝒞_sub, h𝒞_vol⟩ := exists_dyadic_cubes_inner hU'_open hU'_bdd (ε := η / 4) (by linarith)
  let W' : Set (Fin n → ℝ) := ⋃ z ∈ 𝒞, dyadicOpenCube d z
  let K' : Set (Fin n → ℝ) := ⋃ z ∈ 𝒞, dyadicClosedCube d z
  have hW'_open : IsOpen W' := isOpen_biUnion fun z _ => isOpen_dyadicOpenCube d z
  have hK'_compact : IsCompact K' := 𝒞.isCompact_biUnion fun z _ => isCompact_dyadicClosedCube d z
  have hK'_sub : K' ⊆ U' := Set.iUnion₂_subset h𝒞_sub
  have hW'_sub_K' : W' ⊆ K' := Set.iUnion₂_mono fun z _ => Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
  let W : Set (Fin n → ℝ) := eQ.symm '' W'
  let K : Set (Fin n → ℝ) := eQ.symm '' K'
  have hW_open : IsOpen W := eQ.symm.toHomeomorph.isOpenMap W' hW'_open
  have hK_compact : IsCompact K := hK'_compact.image eQ.symm.continuous
  have hK_sub : K ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hK'_sub hy
    simpa using hu
  have hW_sub_K : W ⊆ K := Set.image_mono hW'_sub_K'
  have hW_sub_U : W ⊆ U := hW_sub_K.trans hK_sub
  -- Smooth cutoff ζ ∈ C_c^∞(U; [0,1]) with ζ = 1 on K (hence on W)
  obtain ⟨ζ, hζ_smooth, hζ_supp, hζ_tsupp, hζ_bounds, hζ_one⟩ :=
    exists_smooth_cutoff hU_open hK_compact hK_sub
  -- Bound on ‖∇ζ‖
  obtain ⟨Mζ, hMζ⟩ := (hζ_supp.fderiv ℝ).exists_bound_of_continuous (hζ_smooth.continuous_fderiv (by simp))
  have hMζ_nn : 0 ≤ Mζ := le_trans (norm_nonneg _) (hMζ 0)
  -- Positive lower bound on det(F + t (a ⊗ m)) on [-λ, 1-λ]
  obtain ⟨c_det, hc_det_pos, hc_det⟩ := det_rank_one_pos_on_Icc F a m hlam0 hlam1 hP hQ
  -- Continuity of det on the compact ball of matrices around F
  let M₀ : ℝ := frobNorm F + euclidNorm a * euclidNorm m + 1
  -- Find ε_det > 0 such that frobNorm (G₁ - G₂) < ε_det implies |det G₁ - det G₂| < c_det / 2
  have hex_eps_det : ∃ ε_det > 0, ∀ G₁ G₂ : Matrix (Fin n) (Fin n) ℝ,
      frobNorm G₁ ≤ M₀ → frobNorm G₂ ≤ M₀ → frobNorm (G₁ - G₂) < ε_det →
      |G₁.det - G₂.det| < c_det / 2 := by
    -- Use compactness of {G | frobNorm G ≤ M₀} × {G | frobNorm G ≤ M₀} or Metric.uniformContinuousOn_iff
    -- Actually Matrix doesn't have a default MetricSpace, so use uniformity or direct compactness!
    have hcomp_prod : IsCompact ({ G : Matrix (Fin n) (Fin n) ℝ | frobNorm G ≤ M₀ } ×ˢ
        { G : Matrix (Fin n) (Fin n) ℝ | frobNorm G ≤ M₀ }) := by
      have hcomp : IsCompact { G : Matrix (Fin n) (Fin n) ℝ | frobNorm G ≤ M₀ } := by
        have hclosed : IsClosed { G : Matrix (Fin n) (Fin n) ℝ | frobNorm G ≤ M₀ } :=
          isClosed_le continuous_frobNorm continuous_const
        refine IsCompact.of_isClosed_subset
          (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
            isCompact_Icc (a := -M₀) (b := M₀)) hclosed ?_
        intro G hG i _ j _
        have hsq : (G i j) ^ 2 ≤ frobNormSq G := by
          unfold frobNormSq
          exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        have hle : |G i j| ≤ M₀ := by
          rw [← Real.sqrt_sq_eq_abs]; exact le_trans (Real.sqrt_le_sqrt hsq) hG
        exact abs_le.mp hle
      exact hcomp.prod hcomp
    let bad : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
      ({ G | frobNorm G ≤ M₀ } ×ˢ { G | frobNorm G ≤ M₀ }) ∩
      { p | c_det / 2 ≤ |p.1.det - p.2.det| }
    have hbad_compact : IsCompact bad :=
      hcomp_prod.inter_right (isClosed_le continuous_const
        ((continuous_fst.matrix_det.sub continuous_snd.matrix_det).abs))
    by_cases hbad_empty : bad = ∅
    · refine ⟨1, zero_lt_one, fun G₁ G₂ h1 h2 _ => ?_⟩
      by_contra hge
      push Not at hge
      have : (G₁, G₂) ∈ bad := ⟨⟨h1, h2⟩, hge⟩
      rw [hbad_empty] at this; exact this
    · have hbad_ne : bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hbad_empty
      have hcont_d : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          frobNorm (p.1 - p.2)) :=
        continuous_frobNorm.comp (continuous_fst.sub continuous_snd)
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hbad_compact.exists_isMinOn hbad_ne hcont_d.continuousOn
      have hpos : 0 < frobNorm (p₀.1 - p₀.2) := by
        by_contra hle
        have h0 : frobNorm (p₀.1 - p₀.2) = 0 := le_antisymm (not_lt.mp hle) (frobNorm_nonneg _)
        have hsq0 : frobNormSq (p₀.1 - p₀.2) = 0 := by rw [← frobNorm_sq, h0, zero_pow two_ne_zero]
        have heq : p₀.1 = p₀.2 := sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hsq0)
        have hge : c_det / 2 ≤ |p₀.1.det - p₀.2.det| := hp₀_mem.2
        rw [heq, sub_self, abs_zero] at hge
        linarith
      refine ⟨frobNorm (p₀.1 - p₀.2), hpos, fun G₁ G₂ h1 h2 hlt => ?_⟩
      by_contra hge
      push Not at hge
      have hmem : (G₁, G₂) ∈ bad := ⟨⟨h1, h2⟩, hge⟩
      have hmin := hp₀_min hmem
      change frobNorm (p₀.1 - p₀.2) ≤ frobNorm (G₁ - G₂) at hmin
      linarith
  obtain ⟨ε_det, hε_det_pos, hε_det⟩ := hex_eps_det
  -- Choose k : ℕ large enough for:
  -- (1) perturbation term ≤ min 1 (ε_det / 2)
  -- (2) periodic measure error ≤ η / 4
  have hm_norm_pos : 0 < euclidNorm m := by
    unfold euclidNorm
    rw [Real.sqrt_pos]
    have hne : ∃ i, m i ≠ 0 := by by_contra h; push Not at h; exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let C_pert : ℝ := euclidNorm a * Real.sqrt (n : ℝ) * Mζ + 1
  let C_meas : ℝ := 2 * (𝒞.card : ℝ) / euclidNorm m * (1 / (2 : ℝ) ^ d) ^ (n - 1) + 1
  obtain ⟨k, hk_big⟩ := exists_nat_gt (max (max (C_pert / min 1 (ε_det / 2)) (C_meas / (η / 4))) 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) hk_big)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  -- Define φ(x) = (1 / k) * ζ(x) * H(k * (m ⬝ᵥ x)) • a
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    ((k : ℝ)⁻¹ * ζ x * H ((k : ℝ) * dotProduct m x)) • a
  have hdot_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => (k : ℝ) * dotProduct m x) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => ∑ i : Fin n, m i * x i) :=
      ContDiff.sum fun i _ => contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff)
    exact contDiff_const.mul hlin
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_const.mul hζ_smooth).mul (hH_smooth.comp hdot_smooth)).smul contDiff_const
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact hζ_supp.isCompact fun x hx => ?_
    by_contra hnot
    have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [φ, h0])
  have hφ_tsupp : tsupport φ ⊆ U := by
    refine (closure_minimal ?_ hζ_supp.isCompact.isClosed).trans hζ_tsupp
    intro x hx
    by_contra hnot
    have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [φ, h0])
  -- Compute jac φ x explicitly:
  -- jac φ x = (ζ x * deriv H (k * m·x)) • (a ⊗ m) + (k⁻¹ * H (k * m·x)) • (a ⊗ ∇ζ(x))
  let gradζ : (Fin n → ℝ) → (Fin n → ℝ) := fun x j => pderiv ζ j x
  have hjac_φ : ∀ x, jac φ x =
      (ζ x * deriv H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a m +
      ((k : ℝ)⁻¹ * H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a (gradζ x) := by
    intro x
    ext i j
    rw [jac_apply ((hφ_smooth.differentiable (by simp)) x) i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, gradζ]
    have hcoord : (fun y => φ y i) = fun y => (a i * (k : ℝ)⁻¹) * (ζ y * H ((k : ℝ) * dotProduct m y)) := by
      ext y; simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcoord]
    have hda : DifferentiableAt ℝ ζ x := (hζ_smooth.differentiable (by simp)) x
    have hdb : DifferentiableAt ℝ (fun y => H ((k : ℝ) * dotProduct m y)) x :=
      ((hH_smooth.comp hdot_smooth).differentiable (by simp)) x
    unfold pderiv
    rw [fderiv_const_mul (hda.fun_mul hdb), fderiv_fun_mul hda hdb]
    simp only [ContinuousLinearMap.smul_apply, add_apply, smul_eq_mul]
    -- Compute fderiv of y ↦ H(k * m · y) at x in direction e_j
    have hH_chain : fderiv ℝ (fun y => H ((k : ℝ) * dotProduct m y)) x (Pi.single j 1) =
        deriv H ((k : ℝ) * dotProduct m x) * ((k : ℝ) * m j) := by
      have hdot_fderiv : HasFDerivAt (fun y : Fin n → ℝ => (k : ℝ) * dotProduct m y)
          (∑ l : Fin n, ((k : ℝ) * m l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := by
        have hfun : (fun y : Fin n → ℝ => (k : ℝ) * dotProduct m y) =
            fun y => ∑ l : Fin n, ((k : ℝ) * m l) * y l := by
          ext y; simp [dotProduct, Finset.mul_sum, mul_assoc]
        rw [hfun]
        have hsum : ∀ l : Fin n, HasFDerivAt (fun y : Fin n → ℝ => ((k : ℝ) * m l) * y l)
            (((k : ℝ) * m l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) x := fun l => by
          simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt.const_mul ((k : ℝ) * m l)
        simpa using HasFDerivAt.fun_sum fun l _ => hsum l
      have hcomp := (((hH_smooth.differentiable (by simp)) _).hasDerivAt).comp_hasFDerivAt x hdot_fderiv
      change fderiv ℝ (H ∘ fun y => (k : ℝ) * dotProduct m y) x (Pi.single j 1) = _
      rw [hcomp.fderiv]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hH_chain]
    field_simp [hk_ne]
  -- Norm of rank-1 matrix: frobNorm (a ⊗ b) = euclidNorm a * euclidNorm b
  have hfrob_vecMulVec : ∀ u v : Fin n → ℝ, frobNorm (Matrix.vecMulVec u v) = euclidNorm u * euclidNorm v := by
    intro u v
    unfold frobNorm frobNormSq euclidNorm
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    simp only [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  -- Norm of perturbation term is ≤ min 1 (ε_det / 2)
  have hpert_bound : ∀ x,
      frobNorm (((k : ℝ)⁻¹ * H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a (gradζ x)) <
        min 1 (ε_det / 2) := by
    intro x
    have hgrad_le : euclidNorm (gradζ x) ≤ Real.sqrt (n : ℝ) * Mζ := by
      unfold euclidNorm
      have hsum : ∑ j : Fin n, (gradζ x j) ^ 2 ≤ (n : ℝ) * Mζ ^ 2 := by
        calc ∑ j : Fin n, (gradζ x j) ^ 2
            ≤ ∑ _j : Fin n, Mζ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj : |gradζ x j| ≤ Mζ := by
                have h1 : ‖fderiv ℝ ζ x (Pi.single j 1)‖ ≤ ‖fderiv ℝ ζ x‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
                have hpi : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by rw [Pi.norm_single]; norm_num
                rw [hpi, mul_one, Real.norm_eq_abs] at h1
                exact le_trans h1 (hMζ x)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hj 2
          _ = (n : ℝ) * Mζ ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin n, (gradζ x j) ^ 2)
          ≤ Real.sqrt ((n : ℝ) * Mζ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (n : ℝ) * Mζ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hMζ_nn]
    have hsmul_frob : ∀ (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
        frobNorm (c • M) = |c| * frobNorm M := fun c M => by
      unfold frobNorm frobNormSq
      have : ∑ i : Fin n, ∑ j : Fin n, (c * M i j) ^ 2 = c ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hsmul_frob, hfrob_vecMulVec, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have hH1 : |H ((k : ℝ) * dotProduct m x)| ≤ 1 := hH_bound _
    have hprod_le : (k : ℝ)⁻¹ * |H ((k : ℝ) * dotProduct m x)| * (euclidNorm a * euclidNorm (gradζ x)) ≤
        (k : ℝ)⁻¹ * C_pert := by
      have ha_nn : 0 ≤ euclidNorm a := Real.sqrt_nonneg _
      have h1 : |H ((k : ℝ) * dotProduct m x)| * (euclidNorm a * euclidNorm (gradζ x)) ≤
          1 * (euclidNorm a * (Real.sqrt (n : ℝ) * Mζ)) :=
        mul_le_mul hH1 (mul_le_mul_of_nonneg_left hgrad_le ha_nn)
          (mul_nonneg ha_nn (Real.sqrt_nonneg _)) zero_le_one
      have h2 : euclidNorm a * (Real.sqrt (n : ℝ) * Mζ) ≤ C_pert := by
        dsimp [C_pert]; linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (inv_pos.mpr hk_pos))
    have hk_pert : C_pert / min 1 (ε_det / 2) < (k : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk_big
    have hmin_pos : 0 < min 1 (ε_det / 2) := lt_min zero_lt_one (half_pos hε_det_pos)
    have hlt : (k : ℝ)⁻¹ * C_pert < min 1 (ε_det / 2) := by
      rw [inv_mul_lt_iff₀ hk_pos]
      exact (div_lt_iff₀ hmin_pos).mp hk_pert
    exact lt_of_le_of_lt hprod_le hlt
  -- Gradient bound and positive determinant everywhere
  have hgrad_bound : ∀ x, frobNorm (jac φ x) ≤ euclidNorm a * euclidNorm m + 1 := by
    intro x
    rw [hjac_φ x]
    have htri := frobNorm_triangle
      ((ζ x * deriv H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a m)
      (((k : ℝ)⁻¹ * H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a (gradζ x))
    have hsmul_frob : ∀ (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
        frobNorm (c • M) = |c| * frobNorm M := fun c M => by
      unfold frobNorm frobNormSq
      have : ∑ i : Fin n, ∑ j : Fin n, (c * M i j) ^ 2 = c ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have h1 : |ζ x * deriv H ((k : ℝ) * dotProduct m x)| ≤ 1 := by
      have ⟨hz0, hz1⟩ := hζ_bounds x
      have ⟨hd0, hd1⟩ := hH_deriv ((k : ℝ) * dotProduct m x)
      rw [abs_mul, abs_of_nonneg hz0]
      have hd_abs : |deriv H ((k : ℝ) * dotProduct m x)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (deriv H ((k : ℝ) * dotProduct m x))]
    have hmain : frobNorm ((ζ x * deriv H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a m) ≤
        euclidNorm a * euclidNorm m := by
      rw [hsmul_frob, hfrob_vecMulVec]
      exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1
    have hpert := lt_of_lt_of_le (hpert_bound x) (min_le_left _ _)
    linarith
  have hdet_pos : ∀ x ∈ U, 0 < (F + jac φ x).det := by
    intro x _
    let t := ζ x * deriv H ((k : ℝ) * dotProduct m x)
    have ht_mem : t ∈ Set.Icc (-lam) (1 - lam) := by
      have ⟨hz0, hz1⟩ := hζ_bounds x
      have ⟨hd0, hd1⟩ := hH_deriv ((k : ℝ) * dotProduct m x)
      constructor <;> nlinarith
    have hbase_det : c_det ≤ (F + t • Matrix.vecMulVec a m).det := hc_det t ht_mem
    have hG1_le : frobNorm (F + jac φ x) ≤ M₀ :=
      le_trans (frobNorm_triangle F (jac φ x)) (by linarith [hgrad_bound x])
    have hG2_le : frobNorm (F + t • Matrix.vecMulVec a m) ≤ M₀ := by
      have htri := frobNorm_triangle F (t • Matrix.vecMulVec a m)
      have hsmul_frob : frobNorm (t • Matrix.vecMulVec a m) = |t| * (euclidNorm a * euclidNorm m) := by
        unfold frobNorm frobNormSq euclidNorm
        have h1 : ∑ i : Fin n, ∑ j : Fin n, (t * (a i * m j)) ^ 2 =
            t ^ 2 * ((∑ i : Fin n, (a i) ^ 2) * (∑ j : Fin n, (m j) ^ 2)) := by
          simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, h1,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_sq_eq_abs]
      have ht_abs : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2]
      have hle : frobNorm (t • Matrix.vecMulVec a m) ≤ euclidNorm a * euclidNorm m := by
        rw [hsmul_frob]
        exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht_abs
      dsimp [M₀]; linarith
    have hdiff_eq : (F + jac φ x) - (F + t • Matrix.vecMulVec a m) =
        ((k : ℝ)⁻¹ * H ((k : ℝ) * dotProduct m x)) • Matrix.vecMulVec a (gradζ x) := by
      rw [hjac_φ x]; abel
    have hdiff_lt : frobNorm ((F + jac φ x) - (F + t • Matrix.vecMulVec a m)) < ε_det := by
      rw [hdiff_eq]
      exact lt_of_lt_of_le (hpert_bound x) (le_trans (min_le_right _ _) (by linarith))
    have hdet_close := hε_det (F + jac φ x) (F + t • Matrix.vecMulVec a m) hG1_le hG2_le hdiff_lt
    rw [abs_lt] at hdet_close
    linarith
  -- Define open sets U_P and U_Q
  let U_P : Set (Fin n → ℝ) := { x ∈ W | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo δ (lam - δ) }
  let U_Q : Set (Fin n → ℝ) := { x ∈ W | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo (lam + δ) (1 - δ) }
  have hfract_open : ∀ α β : ℝ, 0 < α → β < 1 →
      IsOpen { x : Fin n → ℝ | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo α β } := by
    intro α β hα hβ
    have heq : { x : Fin n → ℝ | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo α β } =
        ⋃ (z : ℤ), { x : Fin n → ℝ | (z : ℝ) + α < (k : ℝ) * dotProduct m x ∧
          (k : ℝ) * dotProduct m x < (z : ℝ) + β } := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⌊(k : ℝ) * dotProduct m x⌋, ?_, ?_⟩ <;> linarith [Int.fract_add_floor ((k : ℝ) * dotProduct m x)]
      · rintro ⟨z, h1, h2⟩
        have hfl : ⌊(k : ℝ) * dotProduct m x⌋ = z :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [Int.fract, hfl]
        constructor <;> linarith
    rw [heq]
    refine isOpen_iUnion fun z => (isOpen_lt continuous_const hdot_smooth.continuous).inter
      (isOpen_lt hdot_smooth.continuous continuous_const)
  have hU_P_open : IsOpen U_P := hW_open.inter (hfract_open δ (lam - δ) hδ0 (by linarith))
  have hU_Q_open : IsOpen U_Q := hW_open.inter (hfract_open (lam + δ) (1 - δ) (by linarith) (by linarith))
  have hU_P_sub : U_P ⊆ U := fun x hx => hW_sub_U hx.1
  have hU_Q_sub : U_Q ⊆ U := fun x hx => hW_sub_U hx.1
  have hdisj : Disjoint U_P U_Q := by
    rw [Set.disjoint_left]
    intro x hxP hxQ
    linarith [hxP.2.2, hxQ.2.1]
  -- On W, ζ = 1 and gradζ = 0!
  have hgradζ_zero_W : ∀ x ∈ W, gradζ x = 0 := by
    intro x hxW
    ext j
    have hev : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hW_open.mem_nhds hxW] with y hy
      exact hζ_one y (hW_sub_K hy)
    dsimp [gradζ, pderiv]
    rw [hev.fderiv_eq]
    simp
  have hval_P : ∀ x ∈ U_P, F + jac φ x = F + (1 - lam) • Matrix.vecMulVec a m := by
    intro x ⟨hxW, hxfr⟩
    rw [hjac_φ x, hζ_one x (hW_sub_K hxW), one_mul, hH_P _ hxfr, hgradζ_zero_W x hxW]
    ext r c; simp [Matrix.vecMulVec_apply]
  have hval_Q : ∀ x ∈ U_Q, F + jac φ x = F - lam • Matrix.vecMulVec a m := by
    intro x ⟨hxW, hxfr⟩
    rw [hjac_φ x, hζ_one x (hW_sub_K hxW), one_mul, hH_Q _ hxfr, hgradζ_zero_W x hxW]
    ext r c; simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  -- Measure lower bound for any subinterval (α, β) ⊆ (0, 1)
  have hmeas_sub : ∀ α β : ℝ, 0 < α → α < β → β < 1 →
      (β - α) * (volume W).toReal - η / 4 ≤
        (volume { x ∈ W | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo α β }).toReal := by
    intro α β hα hαβ hβ
    let S := { x ∈ W | Int.fract ((k : ℝ) * dotProduct m x) ∈ Set.Ioo α β }
    let S' := eQ '' S
    have hS'_eq : S' = { y ∈ W' | Int.fract ((k : ℝ) * euclidNorm m * y ⟨0, by omega⟩) ∈ Set.Ioo α β } := by
      ext y
      simp only [S', S, W, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨⟨y', hy', rfl⟩, hfr⟩, hy_eq⟩
        have hyy : y' = y := by
          have : eQ (eQ.symm y') = y := hy_eq
          simpa using this
        subst hyy
        refine ⟨hy', ?_⟩
        have hdot : dotProduct m (eQ.symm y') = euclidNorm m * y' ⟨0, by omega⟩ := by
          have h0 := hQ_row0 (eQ.symm y')
          have h1 : Q.mulVec (eQ.symm y') = y' := eQ.apply_symm_apply y'
          rw [h1] at h0
          field_simp [ne_of_gt hm_norm_pos] at h0 ⊢
          linarith
        rwa [hdot, ← mul_assoc] at hfr
      · rintro ⟨hyW', hfr⟩
        refine ⟨eQ.symm y, ⟨⟨y, hyW', rfl⟩, ?_⟩, eQ.apply_symm_apply y⟩
        have hdot : dotProduct m (eQ.symm y) = euclidNorm m * y ⟨0, by omega⟩ := by
          have h0 := hQ_row0 (eQ.symm y)
          have h1 : Q.mulVec (eQ.symm y) = y := eQ.apply_symm_apply y
          rw [h1] at h0
          field_simp [ne_of_gt hm_norm_pos] at h0 ⊢
          linarith
        rwa [hdot, ← mul_assoc]
    have hvol_S : volume S = volume S' := (heQ_vol S).symm
    have hvol_W : volume W = volume W' := heQ_symm_vol W'
    rw [hvol_S, hvol_W]
    -- On each dyadic cube z ∈ 𝒞, compute lower bound on volume (dyadicOpenCube d z ∩ S')
    have hcube_lb : ∀ z ∈ 𝒞,
        ENNReal.ofReal ((β - α) * (1 / (2 : ℝ) ^ d) ^ n -
          2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)) ≤
        volume (dyadicOpenCube d z ∩ S') := by
      intro z hz
      cases n with
      | zero => omega
      | succ m' =>
        let i₀ : Fin (m' + 1) := ⟨0, by omega⟩
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i₀
        have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i₀
        let A₀ : Set ℝ := { t : ℝ | t ∈ Set.Ioo ((z i₀ : ℝ) / (2 : ℝ) ^ d) (((z i₀ : ℝ) + 1) / (2 : ℝ) ^ d) ∧
          Int.fract ((k : ℝ) * euclidNorm m * t) ∈ Set.Ioo α β }
        let B₀ : Set (Fin m' → ℝ) := Set.pi Set.univ fun j : Fin m' =>
          Set.Ioo ((z (i₀.succAbove j) : ℝ) / (2 : ℝ) ^ d) (((z (i₀.succAbove j) : ℝ) + 1) / (2 : ℝ) ^ d)
        have hprod_eq : dyadicOpenCube d z ∩ S' = e ⁻¹' (A₀ ×ˢ B₀) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, hS'_eq, Set.mem_setOf_eq,
            e, MeasurableEquiv.piFinSuccAbove, dyadicOpenCube, Set.mem_pi, Set.mem_univ,
            forall_true_left, A₀, B₀]
          constructor
          · rintro ⟨hy_cube, ⟨_, hfr⟩⟩
            exact ⟨⟨hy_cube i₀, hfr⟩, fun j => hy_cube (i₀.succAbove j)⟩
          · rintro ⟨⟨hy0, hfr⟩, hy_rest⟩
            have hy_cube : ∀ i : Fin (m' + 1), y i ∈ Set.Ioo ((z i : ℝ) / (2 : ℝ) ^ d) (((z i : ℝ) + 1) / (2 : ℝ) ^ d) := by
              intro i
              by_cases hi : i = i₀
              · subst hi; exact hy0
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact hy_rest j
            exact ⟨hy_cube, Set.mem_iUnion₂.mpr ⟨z, hz, fun i _ => hy_cube i⟩, hfr⟩
        rw [hprod_eq, hmp.measure_preimage (by
          have hA₀ : MeasurableSet A₀ :=
            measurableSet_Ioo.inter ((measurable_fract_aux.comp (measurable_const.mul measurable_id)) measurableSet_Ioo)
          have hB₀ : MeasurableSet B₀ := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
          exact (hA₀.prod hB₀).nullMeasurableSet)]
        change ENNReal.ofReal _ ≤ (volume.prod volume) (A₀ ×ˢ B₀)
        rw [Measure.prod_prod]
        have hvol_B₀ : volume B₀ = ENNReal.ofReal ((1 / (2 : ℝ) ^ d) ^ m') := by
          rw [volume_pi_pi]
          have h1 : ∀ j : Fin m',
              volume (Set.Ioo ((z (i₀.succAbove j) : ℝ) / (2 : ℝ) ^ d) (((z (i₀.succAbove j) : ℝ) + 1) / (2 : ℝ) ^ d)) =
              ENNReal.ofReal (1 / (2 : ℝ) ^ d) := fun j => by
            rw [Real.volume_Ioo]; congr 1; ring
          simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]
        have hvol_A₀ : ENNReal.ofReal ((β - α) * (1 / (2 : ℝ) ^ d) - 2 / ((k : ℝ) * euclidNorm m)) ≤ volume A₀ := by
          have hab : (z i₀ : ℝ) / (2 : ℝ) ^ d < ((z i₀ : ℝ) + 1) / (2 : ℝ) ^ d :=
            div_lt_div_of_pos_right (by linarith) (by positivity)
          have hlen : ((z i₀ : ℝ) + 1) / (2 : ℝ) ^ d - (z i₀ : ℝ) / (2 : ℝ) ^ d = 1 / (2 : ℝ) ^ d := by ring
          rw [← hlen]
          exact volume_periodic_Ioo_ge hab (mul_pos hk_pos hm_norm_pos) (le_of_lt hα) hαβ (le_of_lt hβ)
        rw [hvol_B₀]
        refine le_trans ?_ (mul_le_mul_left hvol_A₀ _)
        have hpow_eq : (β - α) * (1 / (2 : ℝ) ^ d) ^ (m' + 1) -
            2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (m' + 1 - 1) =
            ((β - α) * (1 / (2 : ℝ) ^ d) - 2 / ((k : ℝ) * euclidNorm m)) * (1 / (2 : ℝ) ^ d) ^ m' := by
          simp only [Nat.add_sub_cancel, pow_succ']; ring
        rw [hpow_eq]
        by_cases hpos : 0 ≤ (β - α) * (1 / (2 : ℝ) ^ d) - 2 / ((k : ℝ) * euclidNorm m)
        · rw [ENNReal.ofReal_mul hpos]
        · have hneg : ((β - α) * (1 / (2 : ℝ) ^ d) - 2 / ((k : ℝ) * euclidNorm m)) * (1 / (2 : ℝ) ^ d) ^ m' ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (by positivity)
          rw [ENNReal.ofReal_of_nonpos hneg]
          exact bot_le
    -- Sum hcube_lb over z ∈ 𝒞
    have hS'_meas : MeasurableSet S' := by
      have hopen : IsOpen S' := eQ.toHomeomorph.isOpenMap S (hW_open.inter (hfract_open α β hα hβ))
      exact hopen.measurableSet
    have hdisj_inter : Set.Pairwise (𝒞 : Set (Fin n → ℤ)) fun z₁ z₂ =>
        Disjoint (dyadicOpenCube d z₁ ∩ S') (dyadicOpenCube d z₂ ∩ S') := fun z₁ _ z₂ _ hne =>
      (dyadicOpenCube_disjoint d hne).mono Set.inter_subset_left Set.inter_subset_left
    have hS'_ge_sum : ∑ z ∈ 𝒞, volume (dyadicOpenCube d z ∩ S') ≤ volume S' := by
      rw [← measure_biUnion_finset hdisj_inter fun z _ => (isOpen_dyadicOpenCube d z).measurableSet.inter hS'_meas]
      exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
    have hW'_vol : volume W' = ∑ z ∈ 𝒞, volume (dyadicOpenCube d z) :=
      measure_biUnion_finset (fun z₁ _ z₂ _ hne => dyadicOpenCube_disjoint d hne)
        fun z _ => (isOpen_dyadicOpenCube d z).measurableSet
    have hcube_vol : ∀ z : Fin n → ℤ, volume (dyadicOpenCube d z) = ENNReal.ofReal ((1 / (2 : ℝ) ^ d) ^ n) := by
      intro z
      unfold dyadicOpenCube
      rw [volume_pi_pi]
      have h1 : ∀ i : Fin n,
          volume (Set.Ioo ((z i : ℝ) / (2 : ℝ) ^ d) (((z i : ℝ) + 1) / (2 : ℝ) ^ d)) =
          ENNReal.ofReal (1 / (2 : ℝ) ^ d) := fun i => by
        rw [Real.volume_Ioo]; congr 1; ring
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hW'_toReal : (volume W').toReal = (𝒞.card : ℝ) * (1 / (2 : ℝ) ^ d) ^ n := by
      rw [hW'_vol]
      simp_rw [hcube_vol, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.toReal_ofReal (by positivity)]
    have hS'_fin : volume S' < ⊤ := lt_of_le_of_lt (measure_mono fun y hy => by
      rw [hS'_eq] at hy; exact hK'_sub (hW'_sub_K' hy.1)) hU'_bdd.measure_lt_top
    have hterm_ge : ∀ z ∈ 𝒞,
        (β - α) * (1 / (2 : ℝ) ^ d) ^ n - 2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1) ≤
        (volume (dyadicOpenCube d z ∩ S')).toReal := by
      intro z hz
      have hfin : volume (dyadicOpenCube d z ∩ S') < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right) hS'_fin
      have hle := ENNReal.toReal_mono hfin.ne (hcube_lb z hz)
      by_cases hpos : 0 ≤ (β - α) * (1 / (2 : ℝ) ^ d) ^ n -
          2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)
      · rwa [ENNReal.toReal_ofReal hpos] at hle
      · linarith [ENNReal.toReal_nonneg (a := volume (dyadicOpenCube d z ∩ S'))]
    have hsum_toReal : ∑ z ∈ 𝒞, (volume (dyadicOpenCube d z ∩ S')).toReal ≤ (volume S').toReal := by
      rw [← ENNReal.toReal_sum fun z _ => (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hS'_fin).ne]
      exact ENNReal.toReal_mono hS'_fin.ne hS'_ge_sum
    have hsum_lb : (𝒞.card : ℝ) * ((β - α) * (1 / (2 : ℝ) ^ d) ^ n -
        2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)) ≤ (volume S').toReal := by
      calc (𝒞.card : ℝ) * ((β - α) * (1 / (2 : ℝ) ^ d) ^ n -
              2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1))
          = ∑ _z ∈ 𝒞, ((β - α) * (1 / (2 : ℝ) ^ d) ^ n -
              2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ 𝒞, (volume (dyadicOpenCube d z ∩ S')).toReal := Finset.sum_le_sum hterm_ge
        _ ≤ (volume S').toReal := hsum_toReal
    have hk_meas : C_meas / (η / 4) < (k : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk_big
    have herr_le : (𝒞.card : ℝ) * (2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)) ≤ η / 4 := by
      have h1 : (𝒞.card : ℝ) * (2 / ((k : ℝ) * euclidNorm m) * (1 / (2 : ℝ) ^ d) ^ (n - 1)) =
          (2 * (𝒞.card : ℝ) / euclidNorm m * (1 / (2 : ℝ) ^ d) ^ (n - 1)) / (k : ℝ) := by
        field_simp [hk_ne, ne_of_gt hm_norm_pos]
      rw [h1]
      have h2 : 2 * (𝒞.card : ℝ) / euclidNorm m * (1 / (2 : ℝ) ^ d) ^ (n - 1) ≤ C_meas := by
        dsimp [C_meas]; linarith
      have h3 : C_meas / (k : ℝ) < η / 4 := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < η / 4)).mp hk_meas
        linarith
      have h4 : (2 * (𝒞.card : ℝ) / euclidNorm m * (1 / (2 : ℝ) ^ d) ^ (n - 1)) / (k : ℝ) ≤
          C_meas / (k : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hk_pos)
      linarith
    rw [hW'_toReal]
    linarith
  -- Deduce measure bounds for U_P and U_Q
  have hvolW_ge : volU - η / 4 ≤ (volume W).toReal := by
    have hW_eq : (volume W).toReal = (volume W').toReal := by rw [heQ_symm_vol]
    have hU_eq : (volume U').toReal = volU := by rw [heQ_vol]
    rw [hW_eq]
    linarith [h𝒞_vol]
  have hvolW_le : (volume W).toReal ≤ volU :=
    ENNReal.toReal_mono hU_fin.ne (measure_mono hW_sub_U)
  have hvol_P : lam * volU - η ≤ (volume U_P).toReal := by
    have h1 := hmeas_sub δ (lam - δ) hδ0 (by linarith [min_le_left lam (1 - lam)]) (by linarith)
    have h2 : (lam - δ - δ) * (volume W).toReal = lam * (volume W).toReal - 2 * δ * (volume W).toReal := by ring
    rw [h2] at h1
    have h3 : 2 * δ * (volume W).toReal ≤ 2 * δ * volU :=
      mul_le_mul_of_nonneg_left hvolW_le (by linarith)
    nlinarith
  have hvol_Q : (1 - lam) * volU - η ≤ (volume U_Q).toReal := by
    have h1 := hmeas_sub (lam + δ) (1 - δ) (by linarith) (by linarith [min_le_right lam (1 - lam)]) (by linarith)
    have h2 : (1 - δ - (lam + δ)) * (volume W).toReal =
        (1 - lam) * (volume W).toReal - 2 * δ * (volume W).toReal := by ring
    rw [h2] at h1
    have h3 : 2 * δ * (volume W).toReal ≤ 2 * δ * volU :=
      mul_le_mul_of_nonneg_left hvolW_le (by linarith)
    nlinarith
  exact ⟨φ, U_P, U_Q, hφ_smooth, hφ_supp, hφ_tsupp, hU_P_open, hU_Q_open, hU_P_sub, hU_Q_sub,
    hdisj, hval_P, hval_Q, hvol_P, hvol_Q, hgrad_bound, hdet_pos⟩

end Rigidity
