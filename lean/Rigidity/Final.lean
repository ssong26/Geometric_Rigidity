import Rigidity.Laminate
import Rigidity.Diffeo
/-! # The sharp constant `1 + √(n-1)` in geometric rigidity with identity boundary values -/
open Finset Matrix MeasureTheory Set Topology

namespace Rigidity
variable {n : ℕ}

theorem distSq_one : distSq (1 : Mat n) = 0 := by
  refine le_antisymm ?_ (distSq_nonneg _)
  have := distSq_le (1 : Mat n)
  simpa [frobSq] using this

/-- **Sharpness.** For every `κ < 1 + √(n-1)` and every nonempty open `Ω` there is a smooth
orientation-preserving diffeomorphism of space, equal to the identity outside a compact subset
of `Ω`, that violates the rigidity inequality with constant `κ`. -/
theorem rigidity_sharp (hn : 2 ≤ n) {κ : ℝ} (hκ : κ < 1 + √((n : ℝ) - 1)) {Ω : Set (Sp n)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u v : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      Function.LeftInverse v u ∧ Function.RightInverse v u ∧
      HasCompactSupport (fun x => u x - x) ∧ tsupport (fun x => u x - x) ⊆ Ω ∧
      (∀ x, 0 < (grad u x).det) ∧
      κ * ∫ x in Ω, distSq (grad u x) < ∫ x in Ω, frobSq (grad u x - 1) := by
  have hκ' : max κ 0 < 1 + √((n : ℝ) - 1) := max_lt hκ (by positivity)
  obtain ⟨σ, hσ, hA⟩ := attains_one hn (le_max_right κ 0) hκ'
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x0 hx0
  set U := Metric.ball x0 r with hU
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 hr).ne' measure_ball_lt_top.ne
  obtain ⟨φ, sφ, cφ, tφ, dφ, iφ⟩ := hA U Metric.isOpen_ball Metric.isBounded_ball (σ * volume.real U / 2)
    (by positivity)
  have sφ1 : ContDiff ℝ 1 φ := sφ.of_le (by exact_mod_cast le_top)
  set u : Sp n → Sp n := fun x => x + φ x with hu
  have hsub : (fun x => u x - x) = φ := by funext x; simp [hu]
  have hg : ∀ x, grad u x = 1 + grad φ x := fun x => grad_id_add sφ1 x
  have su : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_id.add sφ
  have du : ∀ x, 0 < (grad u x).det := fun x => by rw [hg]; exact dφ x
  obtain ⟨v, sv, l1, l2⟩ := diffeo su (by rw [hsub]; exact cφ) du
  refine ⟨u, v, su, sv, l1, l2, by rw [hsub]; exact cφ, by rw [hsub]; exact tφ.trans hrΩ, du, ?_⟩
  have hout : ∀ x, x ∉ U → grad u x = 1 := fun x hx => by
    rw [hg, grad_support fun h => hx (tφ h), add_zero]
  have e1 : ∫ x in Ω, distSq (grad u x) = ∫ x in U, distSq (grad u x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hrΩ fun x hx => by
      rw [hout x hx.2, distSq_one]
  have e2 : ∫ x in Ω, frobSq (grad u x - 1) = ∫ x in U, frobSq (grad u x - 1) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hrΩ fun x hx => by
      rw [hout x hx.2]; simp [frobSq]
  rw [e1, e2]
  have cg : Continuous (grad u) := continuous_grad (su.of_le (by exact_mod_cast le_top))
  have hint : ∀ f : Sp n → ℝ, Continuous f → IntegrableOn f U := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x0 r)).mono_set Metric.ball_subset_closedBall
  have i1 : IntegrableOn (fun x => distSq (grad u x)) U := hint _ (continuous_distSq.comp cg)
  have i2 : IntegrableOn (fun x => frobSq (grad u x - 1)) U :=
    hint _ (continuous_frobSq.comp (cg.sub continuous_const))
  have e3 : ∫ x in U, fκ (max κ 0) (1 + grad φ x)
      = (∫ x in U, frobSq (grad u x - 1)) - max κ 0 * ∫ x in U, distSq (grad u x) := by
    rw [← integral_const_mul, ← integral_sub i2 (i1.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [fκ, hg]
  rw [e3] at iφ
  have h1 : κ * ∫ x in U, distSq (grad u x) ≤ max κ 0 * ∫ x in U, distSq (grad u x) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun x => distSq_nonneg _)
  have h2 : 0 < σ * volume.real U := by positivity
  linarith

/-- **Main theorem.** On any nonempty open `Ω ⊆ ℝⁿ`, `n ≥ 2`, a real `κ` satisfies
`∫_Ω |∇u − I|² ≤ κ ∫_Ω dist²(∇u, SO(n))` for all smooth orientation-preserving diffeomorphisms `u`
equal to the identity outside a compact subset of `Ω` if and only if `κ ≥ 1 + √(n-1)`. -/
theorem rigidity_constant (hn : 2 ≤ n) {Ω : Set (Sp n)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (κ : ℝ) :
    (∀ u v : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
      Function.LeftInverse v u → Function.RightInverse v u →
      HasCompactSupport (fun x => u x - x) → tsupport (fun x => u x - x) ⊆ Ω →
      (∀ x, 0 < (grad u x).det) →
      ∫ x in Ω, frobSq (grad u x - 1) ≤ κ * ∫ x in Ω, distSq (grad u x))
    ↔ 1 + √((n : ℝ) - 1) ≤ κ := by
  constructor
  · intro h
    by_contra hκ
    obtain ⟨u, v, a, b, c, d, e, f, g, hlt⟩ := rigidity_sharp hn (not_le.1 hκ) hΩ hne
    exact absurd (h u v a b c d e f g) (not_le.2 hlt)
  · intro hκ u v a _ _ _ e f g
    refine (rigidity_upper_on hn (a.of_le (by exact_mod_cast le_top)) e f fun x => (g x).le).trans ?_
    exact mul_le_mul_of_nonneg_right hκ (integral_nonneg fun x => distSq_nonneg _)

end Rigidity

#print axioms Rigidity.rigidity_upper_on
#print axioms Rigidity.rigidity_sharp
#print axioms Rigidity.rigidity_constant
