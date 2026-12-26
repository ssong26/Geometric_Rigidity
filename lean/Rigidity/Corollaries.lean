import Rigidity.StepFree
import Rigidity.Final
import Rigidity.PointwiseMore
/-! # The constant without a determinant condition for `n = 3`, and the constants `C(Ω)`, `C(ℝⁿ)` -/
open Finset Matrix MeasureTheory Set Topology

namespace Rigidity
variable {n : ℕ}

/-! ### Proposition 3.9 -/

theorem distSq_le_rot (F : Mat n) {R : Mat n} (hR : R ∈ SO n) : distSq F ≤ frobSq (F - R) :=
  ciInf_le (bdd F) ⟨R, hR⟩

theorem reaches_nodet {κ : ℝ} (h0 : 0 ≤ κ) (hκ : κ < 8 / 3) :
    ∃ σ > 0, Reaches (fκ κ) (1 : Mat 3) σ := by
  set g : ℝ := 64 / 5 - 24 / 5 * κ with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  -- weight `t` with `t / (1 - t) = g / (20 κ + 1)`
  set t : ℝ := g / (g + 20 * κ + 1) with ht
  have hd : 0 < g + 20 * κ + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one hd]; linarith
  have h1t : 1 - t = (20 * κ + 1) / (g + 20 * κ + 1) := by rw [ht]; field_simp; ring
  have h1t0 : 0 < 1 - t := by linarith
  have fA : Reaches (fκ κ) (Matrix.diagonal ![1, 1, -11 / 5] : Mat 3) (1 / 2 * (64 / 5 - 8 * κ) + (1 - 1 / 2) * (64 / 5 - 8 / 5 * κ)) := by
    refine Reaches.step (a := Pi.single 0 (16 / 5)) (m := Pi.single 0 1) (l := 1 / 2) (continuous_fκ κ)
      (by norm_num) (by norm_num) (reaches_const _ ?_) (reaches_const _ ?_)
    · have e : (Matrix.diagonal ![1, 1, -11 / 5] : Mat 3) + (1 - 1 / 2 : ℝ) • vecMulVec (Pi.single 0 (16 / 5)) (Pi.single 0 1)
          = Matrix.diagonal ![13 / 5, 1, -11 / 5] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, Pi.single_apply, Matrix.diagonal]
      rw [e]
      have h1 := distSq_le_rot (Matrix.diagonal ![13 / 5, 1, -11 / 5] : Mat 3) (R := Matrix.diagonal ![1, -1, -1]) (by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
        · simp [det_diagonal, Fin.prod_univ_three])
      have h2 : frobSq ((Matrix.diagonal ![13 / 5, 1, -11 / 5] : Mat 3) - Matrix.diagonal ![1, -1, -1]) = 8 := by
        norm_num [frobSq, Fin.sum_univ_three, Matrix.diagonal]
      have h3 : frobSq ((Matrix.diagonal ![13 / 5, 1, -11 / 5] : Mat 3) - 1) = 64 / 5 := by
        norm_num [frobSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
      rw [h2] at h1; rw [fκ, h3]
      have := mul_le_mul_of_nonneg_left h1 h0; linarith
    · have e : (Matrix.diagonal ![1, 1, -11 / 5] : Mat 3) + (-(1 / 2) : ℝ) • vecMulVec (Pi.single 0 (16 / 5)) (Pi.single 0 1)
          = Matrix.diagonal ![-3 / 5, 1, -11 / 5] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, Pi.single_apply, Matrix.diagonal]
      rw [e]
      have h1 := distSq_le_rot (Matrix.diagonal ![-3 / 5, 1, -11 / 5] : Mat 3) (R := Matrix.diagonal ![-1, 1, -1]) (by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
        · simp [det_diagonal, Fin.prod_univ_three])
      have h2 : frobSq ((Matrix.diagonal ![-3 / 5, 1, -11 / 5] : Mat 3) - Matrix.diagonal ![-1, 1, -1]) = 8 / 5 := by
        norm_num [frobSq, Fin.sum_univ_three, Matrix.diagonal]
      have h3 : frobSq ((Matrix.diagonal ![-3 / 5, 1, -11 / 5] : Mat 3) - 1) = 64 / 5 := by
        norm_num [frobSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
      rw [h2] at h1; rw [fκ, h3]
      have := mul_le_mul_of_nonneg_left h1 h0; linarith
  set β : ℝ := 16 / 5 * (t / (1 - t)) with hβ
  have hβ' : t / (1 - t) = g / (20 * κ + 1) := by
    rw [h1t, ht]; field_simp
  have eA : (1 : Mat 3) + (1 - t) • vecMulVec (Pi.single 2 (-(16 / 5) / (1 - t))) (Pi.single 2 1)
      = Matrix.diagonal ![1, 1, -11 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [vecMulVec_apply, Pi.single_apply, Matrix.diagonal, Matrix.one_apply]
    field_simp; norm_num
  have fB : Reaches (fκ κ) ((1 : Mat 3) + (-t) • vecMulVec (Pi.single 2 (-(16 / 5) / (1 - t))) (Pi.single 2 1))
      (-κ * β ^ 2) := by
    refine reaches_const _ ?_
    set B := (1 : Mat 3) + (-t) • vecMulVec (Pi.single 2 (-(16 / 5) / (1 - t))) (Pi.single 2 1) with hB
    have h2 : frobSq (B - 1) = β ^ 2 := by
      rw [hB, add_sub_cancel_left]
      simp [frobSq, Fin.sum_univ_three, vecMulVec_apply, Pi.single_apply]
      rw [hβ]; field_simp
    have h1 := distSq_le B
    rw [h2] at h1; rw [fκ, h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0, sq_nonneg β]
  refine ⟨_, ?_, Reaches.step (continuous_fκ κ) ht0 ht1 (eA ▸ fA) fB⟩
  have h2 : (1 - t) * β ^ 2 = 256 / 25 * t * (g / (20 * κ + 1)) := by
    rw [← hβ', hβ]; field_simp; norm_num
  have h3 : κ * (256 / 25 * (g / (20 * κ + 1))) < g := by
    rw [show κ * (256 / 25 * (g / (20 * κ + 1))) = (256 / 25 * κ) * g / (20 * κ + 1) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg h0 hg0.le]
  have h4 := mul_lt_mul_of_pos_left h3 ht0
  have h5 : t * (1 / 2 * (64 / 5 - 8 * κ) + (1 - 1 / 2) * (64 / 5 - 8 / 5 * κ)) = t * g := by rw [hg]; ring
  rw [h5]
  have h6 : (1 - t) * (-κ * β ^ 2) = -(κ * ((1 - t) * β ^ 2)) := by ring
  rw [h6, h2]
  linarith

theorem grad_sub_id {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u) (x : Sp n) :
    grad u x = 1 + grad (fun y => u y - y) x := by
  have h : ContDiff ℝ 1 fun y => u y - y := hu.sub contDiff_id
  rw [← grad_id_add h]
  congr 1; funext y; simp

theorem grad_out {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u) {x : Sp n}
    (hx : x ∉ tsupport fun y => u y - y) : grad u x = 1 := by
  rw [grad_sub_id hu, grad_support hx, add_zero]

/-- **Proposition 3.9.** Without a condition on the determinant the constant for `n = 3` is at
least `8/3`. -/
theorem nodet_three {κ : ℝ} (hκ : κ < 8 / 3) {Ω : Set (Sp 3)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Sp 3 → Sp 3, ContDiff ℝ (⊤ : ℕ∞) u ∧
      HasCompactSupport (fun x => u x - x) ∧ tsupport (fun x => u x - x) ⊆ Ω ∧
      κ * ∫ x in Ω, distSq (grad u x) < ∫ x in Ω, frobSq (grad u x - 1) := by
  obtain ⟨σ, hσ, hA⟩ := reaches_nodet (le_max_right κ 0) (max_lt hκ (by norm_num))
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x0 hx0
  set U := Metric.ball x0 r with hU
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 hr).ne' measure_ball_lt_top.ne
  obtain ⟨φ, sφ, cφ, tφ, iφ⟩ := hA U Metric.isOpen_ball Metric.isBounded_ball (σ * volume.real U / 2)
    (by positivity)
  have sφ1 : ContDiff ℝ 1 φ := sφ.of_le (by exact_mod_cast le_top)
  set u : Sp 3 → Sp 3 := fun x => x + φ x with hu
  have hsub : (fun x => u x - x) = φ := by funext x; simp [hu]
  have hg : ∀ x, grad u x = 1 + grad φ x := fun x => grad_id_add sφ1 x
  have su : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_id.add sφ
  refine ⟨u, su, by rw [hsub]; exact cφ, by rw [hsub]; exact tφ.trans hrΩ, ?_⟩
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
  have i1 : IntegrableOn (fun x => distSq (grad u x)) U :=
    integrableOn_bounded (continuous_distSq.comp cg) Metric.isBounded_ball
  have i2 : IntegrableOn (fun x => frobSq (grad u x - 1)) U :=
    integrableOn_bounded (continuous_frobSq.comp (cg.sub continuous_const)) Metric.isBounded_ball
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

/-! ### The best rotation is the identity -/

theorem grad_mulVec {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (M : Mat n) (x : Sp n) :
    grad (fun y => M *ᵥ φ y) x = M * grad φ x := by
  set L : Sp n →L[ℝ] Sp n := LinearMap.toContinuousLinearMap (Matrix.toLin' M) with hL
  have h : fderiv ℝ (fun y => M *ᵥ φ y) x = L.comp (fderiv ℝ φ x) :=
    (L.hasFDerivAt.comp x (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
  ext i j
  rw [grad_apply, h, Matrix.mul_apply]
  simp only [grad_apply]; rfl

theorem integral_trace_mul {φ : Sp n → Sp n} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (M : Mat n) : ∫ x, (M * grad φ x).trace = 0 := by
  simp_rw [← grad_mulVec hφ]
  refine integral_trace_grad ?_ ?_
  · exact (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).contDiff.comp hφ
  · refine HasCompactSupport.intro hc.isCompact fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, mulVec_zero]

theorem frobSq_shift (G R : Mat n) :
    frobSq (1 + G - R) = frobSq G + 2 * ((1 - R)ᵀ * G).trace + frobSq (1 - R) := by
  have h : ((1 - R)ᵀ * G).trace = ∑ i, ∑ j, (1 - R) i j * G i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_comm
  rw [h]
  simp only [frobSq, mul_sum, ← sum_add_distrib, Matrix.add_apply, Matrix.sub_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- On a bounded open set the minimum over all matrices `R` is attained at `R = I`. -/
theorem min_at_one {Ω : Set (Sp n)} (hb : Bornology.IsBounded Ω) {u : Sp n → Sp n}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport fun x => u x - x)
    (hs : tsupport (fun x => u x - x) ⊆ Ω) (R : Mat n) :
    ∫ x in Ω, frobSq (grad u x - 1) ≤ ∫ x in Ω, frobSq (grad u x - R) := by
  have hφ : ContDiff ℝ 1 fun x => u x - x := hu.sub contDiff_id
  set φ : Sp n → Sp n := fun x => u x - x
  have cg := continuous_grad hφ
  have hfin : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have i1 : IntegrableOn (fun x => frobSq (grad φ x)) Ω := integrableOn_bounded (continuous_frobSq.comp cg) hb
  have i2 : IntegrableOn (fun x => 2 * ((1 - R)ᵀ * grad φ x).trace) Ω :=
    integrableOn_bounded (continuous_const.mul (continuous_const.matrix_mul cg).matrix_trace) hb
  have i3 : IntegrableOn (fun _ : Sp n => frobSq (1 - R)) Ω := integrableOn_const hfin
  have e1 : ∀ x, frobSq (grad u x - 1) = frobSq (grad φ x) := fun x => by
    rw [grad_sub_id hu, add_sub_cancel_left]
  have e2 : ∀ x, frobSq (grad u x - R) = frobSq (grad φ x) + 2 * ((1 - R)ᵀ * grad φ x).trace + frobSq (1 - R) :=
    fun x => by rw [grad_sub_id hu, frobSq_shift]
  have e3 : ∫ x in Ω, ((1 - R)ᵀ * grad φ x).trace = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [grad_support fun h => hx (hs h)]; simp]
    exact integral_trace_mul hφ hc _
  simp_rw [e1, e2]
  have e4 := integral_add (i1.add i2) i3
  have e5 := integral_add i1 i2
  simp only [Pi.add_apply] at e4
  rw [e4, e5, integral_const_mul, e3]
  have : 0 ≤ ∫ _ in Ω, frobSq (1 - R) := integral_nonneg fun _ => frobSq_nonneg _
  linarith

/-- On `ℝⁿ` the integral is infinite for every other `R`. -/
theorem lintegral_top (hn : 1 ≤ n) {u : Sp n → Sp n}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport fun x => u x - x) {R : Mat n} (hR : R ≠ 1) :
    ∫⁻ x, ENNReal.ofReal (frobSq (grad u x - R)) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NoncompactSpace (Sp n) := NormedSpace.noncompactSpace ℝ (Sp n)
  set K := tsupport fun x => u x - x
  have hK : volume Kᶜ = ⊤ := by
    have h1 : volume (Set.univ : Set (Sp n)) = ⊤ := measure_univ_of_isAddLeftInvariant volume
    have h2 : volume (Set.univ : Set (Sp n)) ≤ volume K + volume Kᶜ := by
      rw [← union_compl_self K]; exact measure_union_le _ _
    rw [h1, top_le_iff, ENNReal.add_eq_top] at h2
    exact h2.resolve_left hc.isCompact.measure_lt_top.ne
  have hpos : 0 < frobSq (1 - R) := lt_of_le_of_ne (frobSq_nonneg _) fun h =>
    hR (sub_eq_zero.1 (frobSq_eq_zero h.symm)).symm
  refine top_le_iff.1 ?_
  calc (⊤ : ENNReal) = ∫⁻ _ in Kᶜ, ENNReal.ofReal (frobSq (1 - R)) := by
        rw [setLIntegral_const, hK, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    _ = ∫⁻ x in Kᶜ, ENNReal.ofReal (frobSq (grad u x - R)) :=
        setLIntegral_congr_fun hc.isCompact.isClosed.measurableSet.compl fun x hx => by
          simp only [grad_out hu hx]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem integrable_dist {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport fun x => u x - x) :
    Integrable fun x => distSq (grad u x) :=
  (continuous_distSq.comp (continuous_grad hu)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact fun x hx => by
      show distSq (grad u x) = 0
      rw [grad_out hu hx, distSq_one])

theorem integrable_frob {u : Sp n → Sp n} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport fun x => u x - x) :
    Integrable fun x => frobSq (grad u x - 1) := by
  have h1 : Continuous fun x => grad u x - 1 := (continuous_grad hu).sub continuous_const
  have h2 : Continuous fun x => frobSq (grad u x - 1) := continuous_frobSq.comp h1
  refine h2.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact fun x hx => ?_)
  rw [grad_out hu hx]; simp [frobSq]

/-- The denominator is positive as soon as `u` is not trivial. No condition on the determinant. -/
theorem denominator_pos (hn : 2 ≤ n) {Ω : Set (Sp n)} {u : Sp n → Sp n}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport fun x => u x - x)
    (hs : tsupport (fun x => u x - x) ⊆ Ω) (h : 0 < ∫ x in Ω, frobSq (grad u x - 1)) :
    0 < ∫ x in Ω, distSq (grad u x) := by
  refine lt_of_le_of_ne (integral_nonneg fun x => distSq_nonneg _) fun h0 => ?_
  have h1 : ∫ x, distSq (grad u x) = 0 := by
    rw [h0, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [grad_out hu fun h => hx (hs h), distSq_one]]
  have h2 : (fun x => distSq (grad u x)) = fun _ => 0 := by
    refine (Continuous.ae_eq_iff_eq volume (continuous_distSq.comp (continuous_grad hu)) continuous_const).1 ?_
    exact (integral_eq_zero_iff_of_nonneg (fun x => distSq_nonneg _) (integrable_dist hu hc)).1 h1
  have hdet : ∀ x, 0 ≤ (grad u x).det := fun x => by
    obtain ⟨R, hR, hd⟩ := exists_distSq (grad u x)
    have h3 : distSq (grad u x) = 0 := congrFun h2 x
    rw [h3] at hd
    rw [sub_eq_zero.1 (frobSq_eq_zero hd.symm), hR.2]; norm_num
  have h4 := rigidity_upper_on hn hu hc hs hdet
  rw [← h0, mul_zero] at h4
  linarith

/-! ### Lower bounds for `C(Ω)` and `C(ℝⁿ)` -/

/-- `C` is a rigidity constant on the bounded set `Ω` for the smooth maps that equal the identity
near `∂Ω`. The constant `C(Ω)` of the general estimate, for all `u ∈ W^{1,2}`, has this property. -/
def RigidOn (Ω : Set (Sp n)) (C : ℝ) : Prop :=
  ∀ u : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport (fun x => u x - x) →
    tsupport (fun x => u x - x) ⊆ Ω → 0 < ∫ x in Ω, distSq (grad u x) →
    ∃ R ∈ SO n, ∫ x in Ω, frobSq (grad u x - R) ≤ C * ∫ x in Ω, distSq (grad u x)

/-- The same on `ℝⁿ`, where the left-hand side may be infinite. -/
def RigidSpace (n : ℕ) (C : ℝ) : Prop :=
  ∀ u : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport (fun x => u x - x) →
    0 < ∫ x, distSq (grad u x) →
    ∃ R ∈ SO n, ∫⁻ x, ENNReal.ofReal (frobSq (grad u x - R)) ≤ ENNReal.ofReal (C * ∫ x, distSq (grad u x))

theorem lt_of_rigidOn (hn : 2 ≤ n) {Ω : Set (Sp n)} (hb : Bornology.IsBounded Ω) {κ C : ℝ}
    (h0 : 0 ≤ κ) (hC : RigidOn Ω C) {u : Sp n → Sp n} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport fun x => u x - x) (hs : tsupport (fun x => u x - x) ⊆ Ω)
    (h : κ * ∫ x in Ω, distSq (grad u x) < ∫ x in Ω, frobSq (grad u x - 1)) : κ < C := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hp := denominator_pos hn hu1 hc hs
    (lt_of_le_of_lt (mul_nonneg h0 (integral_nonneg fun x => distSq_nonneg _)) h)
  obtain ⟨R, _, h1⟩ := hC u hu hc hs hp
  exact lt_of_mul_lt_mul_right (h.trans_le ((min_at_one hb hu1 hc hs R).trans h1)) hp.le

theorem lt_of_rigidSpace (hn : 2 ≤ n) {κ C : ℝ}
    (h0 : 0 ≤ κ) (hC : RigidSpace n C) {u : Sp n → Sp n} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport fun x => u x - x)
    (h : κ * ∫ x, distSq (grad u x) < ∫ x, frobSq (grad u x - 1)) : κ < C := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have h2 : 0 < ∫ x, frobSq (grad u x - 1) :=
    lt_of_le_of_lt (mul_nonneg h0 (integral_nonneg fun x => distSq_nonneg _)) h
  have hp : 0 < ∫ x, distSq (grad u x) := by
    have := denominator_pos (Ω := Set.univ) hn hu1 hc (subset_univ _) (by simpa using h2)
    simpa using this
  obtain ⟨R, _, h1⟩ := hC u hu hc hp
  by_cases hR : R = 1
  · subst hR
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_frob hu1 hc)
      (Filter.Eventually.of_forall fun x => frobSq_nonneg _)] at h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff').1 h1
    rcases h3 with h3 | h3
    · exact lt_of_mul_lt_mul_right (h.trans_le h3) hp.le
    · exact absurd h3 (not_le.2 h2)
  · rw [lintegral_top (by omega) hu1 hc hR] at h1
    exact absurd (top_le_iff.1 h1) ENNReal.ofReal_ne_top

/-- **Corollary 1.3**, bounded sets. -/
theorem const_ge_on (hn : 2 ≤ n) {Ω : Set (Sp n)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) {C : ℝ} (hC : RigidOn Ω C) : 1 + √((n : ℝ) - 1) ≤ C := by
  refine le_of_forall_lt fun κ hκ => ?_
  obtain ⟨u, v, a, _, _, _, e, f, _, g⟩ := rigidity_sharp hn (max_lt hκ (by positivity : 0 < 1 + √((n : ℝ) - 1))) hΩ hne
  exact (le_max_left κ 0).trans_lt (lt_of_rigidOn hn hb (le_max_right κ 0) hC a e f g)

/-- **Corollary 1.3**, `ℝⁿ`. -/
theorem const_ge_space (hn : 2 ≤ n) {C : ℝ} (hC : RigidSpace n C) : 1 + √((n : ℝ) - 1) ≤ C := by
  refine le_of_forall_lt fun κ hκ => ?_
  obtain ⟨u, v, a, _, _, _, e, f, _, g⟩ := rigidity_sharp hn
    (max_lt hκ (by positivity : 0 < 1 + √((n : ℝ) - 1))) isOpen_univ univ_nonempty
  exact (le_max_left κ 0).trans_lt (lt_of_rigidSpace hn (le_max_right κ 0) hC a e (by simpa using g))

/-- `C(Ω) ≥ 8/3` for bounded `Ω ⊂ ℝ³`. -/
theorem const_ge_on_three {Ω : Set (Sp 3)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) {C : ℝ} (hC : RigidOn Ω C) : 8 / 3 ≤ C := by
  refine le_of_forall_lt fun κ hκ => ?_
  obtain ⟨u, a, e, f, g⟩ := nodet_three (max_lt hκ (by norm_num : (0:ℝ) < 8 / 3)) hΩ hne
  exact (le_max_left κ 0).trans_lt (lt_of_rigidOn (by norm_num) hb (le_max_right κ 0) hC a e f g)

/-- `C(ℝ³) ≥ 8/3`. -/
theorem const_ge_space_three {C : ℝ} (hC : RigidSpace 3 C) : 8 / 3 ≤ C := by
  refine le_of_forall_lt fun κ hκ => ?_
  obtain ⟨u, a, e, f, g⟩ := nodet_three (max_lt hκ (by norm_num : (0:ℝ) < 8 / 3)) isOpen_univ univ_nonempty
  exact (le_max_left κ 0).trans_lt (lt_of_rigidSpace (by norm_num) (le_max_right κ 0) hC a e (by simpa using g))

/-- `8/3` is larger than the constant `1 + √2` with the determinant condition. -/
theorem nodet_larger : 1 + √((3 : ℕ) - 1 : ℝ) < 8 / 3 := by
  have : √((3 : ℕ) - 1 : ℝ) < 5 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Rigidity
