import Mathlib
/-! # Choosing a phase by averaging -/
open MeasureTheory Set

namespace Rigidity
variable {X : Type*} [MeasurableSpace X]

theorem integral_fract_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    ∫ θ in Ioc (0:ℝ) 1, (Int.fract ⁻¹' Ioo a b).indicator (fun _ => (1:ℝ)) (c + θ) = b - a := by
  set g : ℝ → ℝ := (Int.fract ⁻¹' Ioo a b).indicator fun _ => (1:ℝ) with hg
  have hper : Function.Periodic g 1 := fun t => by
    simp only [hg, Set.indicator, Set.mem_preimage, Int.fract_add_one]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_left g c,
    add_zero, hper.intervalIntegral_add_eq c 0, zero_add, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc]
  have h1 : ∫ t in Ico (0:ℝ) 1, g t = ∫ t in Ico (0:ℝ) 1, (Ioo a b).indicator (fun _ => (1:ℝ)) t := by
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    simp only [hg, Set.indicator, Set.mem_preimage, Int.fract_eq_self.2 ht]
  have h2 : Ioo a b ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩
  rw [h1, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 h2]
  simp [hab]

theorem exists_phase {μ : Measure X} [IsFiniteMeasure μ] {c : X → ℝ} (hc : Measurable c)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' ≤ b')
    (hb' : b' ≤ 1) (α β : ℝ) :
    ∃ θ : ℝ, (α * (b - a) + β * (b' - a')) * μ.real univ ≤
      α * μ.real {x | Int.fract (c x + θ) ∈ Ioo a b} + β * μ.real {x | Int.fract (c x + θ) ∈ Ioo a' b'} := by
  set ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  set G : ℝ → ℝ → X → ℝ → ℝ := fun a b x θ =>
    (Int.fract ⁻¹' Ioo a b).indicator (fun _ => (1:ℝ)) (c x + θ) with hG
  have hm : ∀ a b : ℝ, MeasurableSet (Int.fract ⁻¹' Ioo a b : Set ℝ) := fun a b =>
    measurable_fract measurableSet_Ioo
  have hGm : ∀ a b, Measurable (Function.uncurry (G a b)) := fun a b =>
    (measurable_const.indicator (hm a b)).comp ((hc.comp measurable_fst).add measurable_snd)
  have hGi : ∀ a b, Integrable (Function.uncurry (G a b)) (μ.prod ν) := fun a b =>
    Integrable.of_bound (hGm a b).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      simp only [hG, Function.uncurry, Set.indicator]; split_ifs <;> simp)
  have hin : ∀ a b θ, ∫ x, G a b x θ ∂μ = μ.real {x | Int.fract (c x + θ) ∈ Ioo a b} := by
    intro a b θ
    have hms : MeasurableSet {x | Int.fract (c x + θ) ∈ Ioo a b} :=
      (hc.add_const θ) (hm a b)
    rw [← integral_indicator_one hms]
    rfl
  have hout : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ θ, ∫ x, G a b x θ ∂μ ∂ν = (b - a) * μ.real univ := by
    intro a b h1 h2 h3
    rw [← integral_integral_swap (hGi a b)]
    have : ∀ x, ∫ θ, G a b x θ ∂ν = b - a := fun x => integral_fract_indicator h1 h2 h3 (c x)
    simp_rw [this]
    simp [mul_comm]
  have hI : ∀ a b, Integrable (fun θ => ∫ x, G a b x θ ∂μ) ν := fun a b => (hGi a b).integral_prod_right
  obtain ⟨θ, hθ⟩ := exists_integral_le (((hI a b).const_mul α).add ((hI a' b').const_mul β))
  refine ⟨θ, ?_⟩
  have e := integral_add ((hI a b).const_mul α) ((hI a' b').const_mul β)
  simp only [Pi.add_apply] at hθ
  rw [e, integral_const_mul, integral_const_mul, hout a b ha hab hb, hout a' b' ha' hab' hb', hin, hin] at hθ
  linarith

end Rigidity
