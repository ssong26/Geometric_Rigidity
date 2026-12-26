import Rigidity.Upper
/-! # A smooth map with positive determinant that is the identity outside a compact set is a
diffeomorphism -/
open Finset Matrix MeasureTheory Set Topology

namespace Rigidity
variable {n : ℕ}

theorem fderiv_det (u : Sp n → Sp n) (x : Sp n) : (fderiv ℝ u x).det = (grad u x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']; rfl

/-- Local invertibility. -/
theorem local_homeo {u : Sp n → Sp n} (hu : ContDiff ℝ (⊤ : ℕ∞) u) {x : Sp n}
    (hd : 0 < (grad u x).det) : ∃ e : OpenPartialHomeomorph (Sp n) (Sp n), x ∈ e.source ∧ (e : Sp n → Sp n) = u ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (u x) := by
  have hne : (fderiv ℝ u x).det ≠ 0 := by rw [fderiv_det]; exact hd.ne'
  set L := (fderiv ℝ u x).toContinuousLinearEquivOfDetNeZero hne with hL
  have hf : HasFDerivAt u (L : Sp n →L[ℝ] Sp n) x := by
    have := (hu.differentiable (by simp) x).hasFDerivAt
    have e : (L : Sp n →L[ℝ] Sp n) = fderiv ℝ u x := by
      rw [hL]; exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hne
    rw [e]; exact this
  refine ⟨hu.contDiffAt.toOpenPartialHomeomorph u hf (by simp), hu.contDiffAt.mem_toOpenPartialHomeomorph_source hf (by simp),
    hu.contDiffAt.toOpenPartialHomeomorph_coe hf (by simp), ?_⟩
  exact hu.contDiffAt.to_localInverse hf (by simp)

theorem diffeo {u : Sp n → Sp n} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport fun x => u x - x)
    (hd : ∀ x, 0 < (grad u x).det) :
    ∃ v : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) v ∧ Function.LeftInverse v u ∧ Function.RightInverse v u := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hout : ∀ x, x ∉ tsupport (fun x => u x - x) → u x = x := fun x hx =>
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => u x - x) hx)
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Sp n)
  set B := Metric.closedBall (0 : Sp n) r with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have houtB : ∀ x, x ∉ B → u x = x := fun x hx => hout x fun h => hx (hr h)
  -- open map
  have hopen : IsOpenMap u := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨e, hx, he, -⟩ := local_homeo hu (hd x)
    have := e.map_nhds_eq hx
    rw [he] at this; exact this.ge
  -- closed range
  have hclosed : IsClosed (range u) := by
    have : range u = u '' B ∪ (interior B)ᶜ ∪ range u := by
      ext y; constructor
      · intro h; exact Or.inr h
      · rintro ((⟨x, _, rfl⟩ | h) | h)
        · exact ⟨x, rfl⟩
        · by_cases hy : y ∈ B
          · -- boundary point: limit of fixed points
            have h1 : y ∈ closure Bᶜ := by rw [closure_compl]; exact h
            have h2 : IsClosed {x : Sp n | u x = x} := isClosed_eq hu.continuous continuous_id
            exact ⟨y, closure_minimal (fun x hx => houtB x hx) h2 h1⟩
          · exact ⟨y, houtB y hy⟩
        · exact h
    have h3 : range u = u '' B ∪ (interior B)ᶜ := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ B
        · exact Or.inl ⟨x, hx, rfl⟩
        · right; rw [houtB x hx]; exact fun h => hx (interior_subset h)
      · rw [this]; exact subset_union_left
    rw [h3]
    exact (hBc.image hu.continuous).isClosed.union isOpen_interior.isClosed_compl
  have hsurj : Function.Surjective u := by
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ ⟨u 0, 0, rfl⟩
  -- injectivity, by comparing volumes
  have hinj : Function.Injective u := by
    intro x₁ x₂ h12
    by_contra hne
    obtain ⟨O₁, O₂, o1, o2, m1, m2, hdis⟩ := t2_separation hne
    set O := u '' O₁ ∩ u '' O₂ with hO
    have oO : IsOpen O := (hopen _ o1).inter (hopen _ o2)
    have nO : O.Nonempty := ⟨u x₁, ⟨x₁, m1, rfl⟩, ⟨x₂, m2, h12.symm⟩⟩
    -- a large ball containing everything relevant
    obtain ⟨ρ, hρ⟩ := ((hBc.isBounded.union Bornology.isBounded_singleton).subset_closedBall (0 : Sp n) :
      ∃ ρ, B ∪ {u x₁} ⊆ Metric.closedBall 0 ρ)
    set D := Metric.ball (0 : Sp n) (ρ + 1) with hD
    have hBD : B ⊆ D := fun x hx => by
      have := hρ (Or.inl hx); rw [mem_closedBall_zero_iff] at this
      rw [hD, mem_ball_zero_iff]; linarith
    have hyD : u x₁ ∈ D := by
      have := hρ (Or.inr rfl); rw [mem_closedBall_zero_iff] at this
      rw [hD, mem_ball_zero_iff]; linarith
    have hfinD : volume D ≠ ⊤ := measure_ball_lt_top.ne
    -- preimages of `D` lie in `D`
    have hpre : ∀ x, u x ∈ D → x ∈ D := fun x hx => by
      by_cases h : x ∈ B
      · exact hBD h
      · rwa [houtB x h] at hx
    have mO1 : MeasurableSet (D ∩ O₁) := (Metric.isOpen_ball.inter o1).measurableSet
    have mO2 : MeasurableSet (D \ O₁) := Metric.isOpen_ball.measurableSet.diff o1.measurableSet
    have hcov : D ⊆ u '' (D ∩ O₁) ∪ u '' (D \ O₁) := by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      have hx := hpre x hy
      by_cases h : x ∈ O₁
      · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, h⟩, rfl⟩
    have hov : D ∩ O ⊆ u '' (D ∩ O₁) ∩ u '' (D \ O₁) := by
      rintro y ⟨hy, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      exact ⟨⟨a, ⟨hpre a hy, ha⟩, rfl⟩,
        ⟨b, ⟨hpre b (by rw [hab]; exact hy), fun h => Set.disjoint_left.1 hdis h hb⟩, hab⟩⟩
    have hposO : 0 < volume (D ∩ O) :=
      (Metric.isOpen_ball.inter oO).measure_pos volume ⟨u x₁, hyD, ⟨x₁, m1, rfl⟩, ⟨x₂, m2, h12.symm⟩⟩
    have him : ∀ s, MeasurableSet s → volume (u '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ u x).det| :=
      fun s hs => addHaar_image_le_lintegral_abs_det_fderiv volume hs fun x _ =>
        (hu.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    have mu1 : MeasurableSet (u '' (D ∩ O₁)) := (hopen _ (Metric.isOpen_ball.inter o1)).measurableSet
    -- total Jacobian of `D` is `|D|`
    have hJ : ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ u x).det| = volume D := by
      have hφ : ContDiff ℝ 1 fun x => u x - x := hu1.sub contDiff_id
      have hg : ∀ x, grad u x = 1 + grad (fun x => u x - x) x := fun x => by
        rw [← grad_id_add hφ]; congr 1; funext y; simp
      have h1 := integral_det_grad hφ hc
      have hz : ∀ x, x ∉ D → (grad u x).det - 1 = 0 := fun x hx => by
        rw [hg, grad_support fun h => hx (hBD (hr h))]; simp
      simp_rw [← hg] at h1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h1
      have hcd : Continuous fun x => (grad u x).det := (continuous_grad hu1).matrix_det
      have hi : IntegrableOn (fun x => (grad u x).det) D :=
        (hcd.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Sp n) (ρ+1))).mono_set
          Metric.ball_subset_closedBall
      rw [integral_sub hi (integrableOn_const hfinD), sub_eq_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
      have h2 : ∀ x, ENNReal.ofReal |(fderiv ℝ u x).det| = ENNReal.ofReal (grad u x).det := fun x => by
        rw [fderiv_det, abs_of_pos (hd x)]
      simp_rw [h2]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (hd x).le), h1]
      exact ENNReal.ofReal_toReal hfinD
    have key : volume D + volume (D ∩ O) ≤ volume D := by
      calc volume D + volume (D ∩ O)
          ≤ volume (u '' (D ∩ O₁) ∪ u '' (D \ O₁)) + volume (u '' (D ∩ O₁) ∩ u '' (D \ O₁)) :=
            add_le_add (measure_mono hcov) (measure_mono hov)
        _ = volume (u '' (D ∩ O₁)) + volume (u '' (D \ O₁)) := measure_union_add_inter' mu1 _
        _ ≤ (∫⁻ x in D ∩ O₁, ENNReal.ofReal |(fderiv ℝ u x).det|)
            + ∫⁻ x in D \ O₁, ENNReal.ofReal |(fderiv ℝ u x).det| := add_le_add (him _ mO1) (him _ mO2)
        _ = ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ u x).det| := lintegral_inter_add_sdiff _ _ o1.measurableSet
        _ = volume D := hJ
    have : volume D < volume D + volume (D ∩ O) := ENNReal.lt_add_right hfinD hposO.ne'
    exact absurd key (not_le.2 this)
  -- the inverse
  set E := Equiv.ofBijective u ⟨hinj, hsurj⟩ with hE
  refine ⟨E.symm, ?_, E.left_inv, E.right_inv⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨e, hx, he, hs⟩ := local_homeo hu (hd x)
  refine hs.congr_of_eventuallyEq ?_
  have : e.target ∈ 𝓝 (u x) := by
    rw [← he]; exact e.open_target.mem_nhds (e.map_source hx)
  filter_upwards [this] with z hz
  apply hinj
  have h1 : u (E.symm z) = z := E.right_inv z
  rw [h1, ← he, e.right_inv hz]

end Rigidity
