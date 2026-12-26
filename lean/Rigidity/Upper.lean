import Rigidity.NullLagrangian
/-! # The upper bound: geometric rigidity with constant `1 + √(n−1)` -/
open Finset Matrix MeasureTheory

namespace Rigidity
variable {n : ℕ}

/-- `dist²(F, SO(n))` in the Frobenius norm. -/
noncomputable def distSq (F : Mat n) : ℝ := ⨅ R : SO n, frobSq (F - (R : Mat n))

theorem one_mem_SO : (1 : Mat n) ∈ SO n := by simp [SO]
instance : Nonempty (SO n) := ⟨⟨1, one_mem_SO⟩⟩

theorem bdd (F : Mat n) : BddBelow (Set.range fun R : SO n => frobSq (F - (R : Mat n))) :=
  ⟨0, by rintro _ ⟨R, rfl⟩; exact frobSq_nonneg _⟩

theorem distSq_nonneg (F : Mat n) : 0 ≤ distSq F := le_ciInf fun _ => frobSq_nonneg _

theorem distSq_le (F : Mat n) : distSq F ≤ frobSq (F - 1) := ciInf_le (bdd F) ⟨1, one_mem_SO⟩

theorem continuous_frobSq : Continuous (frobSq : Mat n → ℝ) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

theorem SO_entry {R : Mat n} (hR : R ∈ SO n) (i j : Fin n) : |R i j| ≤ 1 := by
  have h1 := congrFun (congrFun hR.1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : R i j ^ 2 ≤ ∑ k, Rᵀ j k * R k j := by
    have := single_le_sum (f := fun k => Rᵀ j k * R k j)
      (fun k _ => mul_self_nonneg (R k j)) (mem_univ i)
    simpa [sq] using this
  rw [h1] at h2
  exact (sq_le_one_iff_abs_le_one _).1 h2

theorem isCompact_SO : IsCompact (SO n) := by
  have hcl : IsClosed (SO n) := by
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact (continuous_id.matrix_transpose).matrix_mul continuous_id
    · exact continuous_id.matrix_det
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact hK.of_isClosed_subset hcl fun R hR i _ j _ => abs_le.1 (SO_entry hR i j)

theorem continuous_distSq : Continuous (distSq : Mat n → ℝ) := by
  have h := isCompact_SO.continuous_sInf (f := fun F R : Mat n => frobSq (F - R))
    (continuous_frobSq.comp (continuous_fst.sub continuous_snd))
  have : (distSq : Mat n → ℝ) = fun F => sInf ((fun R => frobSq (F - R)) '' SO n) := by
    funext F
    rw [distSq, sInf_image']
  rw [this]; exact h

theorem pointwise_distSq (hn : 2 ≤ n) (F : Mat n) (hF : 0 ≤ F.det) :
    frobSq (F - 1) + 2 * (F - 1).trace - 2 * (F.det - 1) ≤ (1 + √((n : ℝ) - 1)) * distSq F := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsq : (n : ℝ) = √((n : ℝ) - 1) ^ 2 + 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [distSq, Real.mul_iInf_of_nonneg (by positivity)]
  exact le_ciInf fun R => pointwise hq hsq F R R.2 hF

/-- **Rigidity estimate with constant `1 + √(n−1)`.** If `u` is `C¹`, equals the identity outside a
compact set and `det ∇u ≥ 0`, then `∫ |∇u − I|² ≤ (1 + √(n−1)) ∫ dist²(∇u, SO(n))`. -/
theorem rigidity_upper (hn : 2 ≤ n) {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport fun x => u x - x) (hdet : ∀ x, 0 ≤ (grad u x).det) :
    ∫ x, frobSq (grad u x - 1) ≤ (1 + √((n : ℝ) - 1)) * ∫ x, distSq (grad u x) := by
  set φ : Sp n → Sp n := fun x => u x - x with hφd
  have hφ : ContDiff ℝ 1 φ := hu.sub contDiff_id
  have huφ : ∀ x, grad u x = 1 + grad φ x := by
    intro x
    rw [← grad_id_add hφ]
    congr 1; funext y; simp [hφd]
  have hz : ∀ x, x ∉ tsupport φ → grad u x = 1 := fun x hx => by
    rw [huφ, grad_support hx, add_zero]
  have hg := continuous_grad hu
  have i1 : Integrable fun x => frobSq (grad u x - 1) :=
    (continuous_frobSq.comp (hg.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun x hx => by simp [hz x hx, frobSq])
  have i2 : Integrable fun x => distSq (grad u x) :=
    (continuous_distSq.comp hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun x hx => by
        show distSq (grad u x) = 0
        rw [hz x hx]
        exact le_antisymm ((distSq_le 1).trans (by simp [frobSq])) (distSq_nonneg _))
  have i3 : Integrable fun x => (grad u x - 1).trace :=
    ((hg.sub continuous_const).matrix_trace).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun x hx => by simp [hz x hx])
  have i4 : Integrable fun x => (grad u x).det - 1 :=
    (hg.matrix_det.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun x hx => by simp [hz x hx])
  have t0 : ∫ x, (grad u x - 1).trace = 0 := by
    rw [← integral_trace_grad hφ hc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [huφ x])
  have d0 : ∫ x, ((grad u x).det - 1) = 0 := by
    rw [← integral_det_grad hφ hc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [huφ x])
  calc ∫ x, frobSq (grad u x - 1)
      = ∫ x, (frobSq (grad u x - 1) + 2 * (grad u x - 1).trace - 2 * ((grad u x).det - 1)) := by
        have e1 := integral_sub (i1.add (i3.const_mul 2)) (i4.const_mul 2)
        have e2 := integral_add i1 (i3.const_mul 2)
        simp only [Pi.add_apply] at e1
        rw [e1, e2, integral_const_mul, integral_const_mul, t0, d0]; ring
    _ ≤ ∫ x, (1 + √((n : ℝ) - 1)) * distSq (grad u x) :=
        integral_mono ((i1.add (i3.const_mul 2)).sub (i4.const_mul 2)) (i2.const_mul _)
          fun x => pointwise_distSq hn _ (hdet x)
    _ = _ := integral_const_mul _ _

/-- The same estimate on a set `Ω` that contains the support of `u − id`. -/
theorem rigidity_upper_on (hn : 2 ≤ n) {Ω : Set (Sp n)} {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport fun x => u x - x) (hΩ : tsupport (fun x => u x - x) ⊆ Ω)
    (hdet : ∀ x, 0 ≤ (grad u x).det) :
    ∫ x in Ω, frobSq (grad u x - 1) ≤ (1 + √((n : ℝ) - 1)) * ∫ x in Ω, distSq (grad u x) := by
  have hz : ∀ x, x ∉ Ω → grad u x = 1 := fun x hx => by
    have h1 := grad_id_add (hu.sub contDiff_id) x
    rw [show grad (fun y => u y - id y) x = 0 from grad_support fun h => hx (hΩ h), add_zero] at h1
    rw [← h1]; congr 1; funext y; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx, frobSq],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hz x hx]
      exact le_antisymm ((distSq_le 1).trans (by simp [frobSq])) (distSq_nonneg _)]
  exact rigidity_upper hn hu hc hdet

end Rigidity

#print axioms Rigidity.rigidity_upper
#print axioms Rigidity.rigidity_upper_on
