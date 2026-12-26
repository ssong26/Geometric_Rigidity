import Rigidity.Lemma3_3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open scoped Matrix BigOperators Topology ContDiff
open MeasureTheory Filter

namespace Rigidity

private lemma sum_fin_list_get {α : Type*} (l : List α) (g : α → ℝ) :
    ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun i : Fin (t.length + 1) => g ((a :: t).get i))

/-! ### Global `C^∞` diffeomorphism theorem for compactly supported perturbations -/

/-- A `C^∞` map `u : ℝ^n → ℝ^n` (`n ≥ 1`) with `u(x) = x` outside a compact set and
`det(∇u(x)) > 0` everywhere is a global `C^∞` diffeomorphism of `ℝ^n` onto itself. -/
theorem global_diffeo_of_det_pos_compact_supp {n : ℕ} (hn : 1 ≤ n)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hdet : ∀ x, 0 < (jac u x).det) :
    ∃ e : (Fin n → ℝ) ≃ (Fin n → ℝ),
      (∀ x, e x = u x) ∧
      ContDiff ℝ (⊤ : ℕ∞) e ∧
      ContDiff ℝ (⊤ : ℕ∞) e.symm := by
  classical
  -- Step 1: At every x, jac u x is invertible, giving a local C^∞ OpenPartialHomeomorph hloc x
  have hex_cle : ∀ x, ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), HasFDerivAt u (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := by
    intro x
    let M : Matrix (Fin n) (Fin n) ℝ := jac u x
    have hdet_ne : M.det ≠ 0 := ne_of_gt (hdet x)
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
    have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    let L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := M.mulVec
          invFun := M⁻¹.mulVec
          map_add' := Matrix.mulVec_add M
          map_smul' := Matrix.mulVec_smul M
          left_inv := fun v => by simp [Matrix.mulVec_mulVec, hM_mul']
          right_inv := fun v => by simp [Matrix.mulVec_mulVec, hM_mul] }
    have hL_eq : (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ u x := by
      ext v i
      have hlin : (fderiv ℝ u x).toLinearMap = Matrix.toLin' M :=
        (LinearMap.toMatrix'.symm_apply_apply (fderiv ℝ u x).toLinearMap).symm
      change (M.mulVec v) i = ((fderiv ℝ u x).toLinearMap v) i
      rw [hlin]; rfl
    refine ⟨L, ?_⟩
    rw [hL_eq]
    exact ((hu.differentiable (by simp)) x).hasFDerivAt
  choose L hL using hex_cle
  let hloc : (Fin n → ℝ) → OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) := fun x =>
    (hu.contDiffAt (x := x)).toOpenPartialHomeomorph u (hL x) (by simp)
  have hloc_coe : ∀ x y, hloc x y = u y := fun _ _ => rfl
  have hloc_mem : ∀ x, x ∈ (hloc x).source := fun x =>
    (hu.contDiffAt (x := x)).mem_toOpenPartialHomeomorph_source (hL x) (by simp)
  have hloc_symm_smooth : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (hloc x).symm (u x) := fun x =>
    (hu.contDiffAt (x := x)).to_localInverse (hL x) (by simp)
  -- Step 2: Compact support radius R and bound M_u on closedBall 0 R
  obtain ⟨R0, hR0⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  set R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have hu_out : ∀ x, R ≤ ‖x‖ → u x = x := by
    intro x hx
    have hnot : x ∉ tsupport (fun y => u y - y) := by
      intro hmem
      have hb := hR0 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith [le_max_left R0 0]
    exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => u y - y) hnot)
  have hcb_compact : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨Mu0, hMu0⟩ := (hcb_compact.image hu.continuous).isBounded.subset_closedBall (0 : Fin n → ℝ)
  set Mu : ℝ := max Mu0 R + 1
  have hu_bound_ball : ∀ x, ‖x‖ ≤ R → ‖u x‖ ≤ Mu := by
    intro x hx
    have hmem : u x ∈ u '' Metric.closedBall 0 R := ⟨x, Metric.mem_closedBall.mpr (by simpa using hx), rfl⟩
    have hb := hMu0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith [le_max_left Mu0 R]
  -- Step 3: u is a closed map (properness)
  have hu_closed : IsClosedMap u := by
    intro C hC
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hyseq hlim
    choose xseq hxC hux using hyseq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    let M1 : ℝ := max (‖y‖ + 1) (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k => ‖yseq k‖)
    have hy_le : ∀ k, ‖yseq k‖ ≤ M1 := by
      intro k
      by_cases hk : k < N + 1
      · exact le_trans (Finset.le_sup' (f := fun k => ‖yseq k‖) (Finset.mem_range.mpr hk)) (le_max_right _ _)
      · have hdist : dist (yseq k) y < 1 := hN k (by omega)
        rw [dist_eq_norm] at hdist
        have htri : ‖yseq k‖ ≤ ‖y‖ + 1 := by
          have := norm_sub_norm_le (yseq k) y; linarith
        exact le_trans htri (le_max_left _ _)
    have hx_le : ∀ k, ‖xseq k‖ ≤ max R M1 := by
      intro k
      by_cases hk : ‖xseq k‖ ≤ R
      · exact le_trans hk (le_max_left _ _)
      · have heq : u (xseq k) = xseq k := hu_out (xseq k) (le_of_not_ge hk)
        rw [← heq, hux k]
        exact le_trans (hy_le k) (le_max_right _ _)
    have hx_mem : ∀ k, xseq k ∈ Metric.closedBall (0 : Fin n → ℝ) (max R M1) := fun k =>
      Metric.mem_closedBall.mpr (by simpa using hx_le k)
    obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) (max R M1)).tendsto_subseq hx_mem
    have hx_in_C : x ∈ C := hC.mem_of_tendsto hx_lim (Eventually.of_forall fun k => hxC (φ k))
    have hux_lim : Tendsto (fun k => u (xseq (φ k))) atTop (𝓝 (u x)) :=
      (hu.continuous.continuousAt.tendsto).comp hx_lim
    have hy_sub : Tendsto (fun k => yseq (φ k)) atTop (𝓝 y) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hux_eq : (fun k => u (xseq (φ k))) = fun k => yseq (φ k) := funext fun k => hux (φ k)
    rw [hux_eq] at hux_lim
    exact ⟨x, hx_in_C, tendsto_nhds_unique hux_lim hy_sub⟩
  -- Step 4: Every fiber u⁻¹ {y} is finite
  have hfib_finite : ∀ y, (u ⁻¹' {y}).Finite := by
    intro y
    have hfib_compact : IsCompact (u ⁻¹' {y}) := by
      have hclosed : IsClosed (u ⁻¹' {y}) := isClosed_singleton.preimage hu.continuous
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin n → ℝ) (max R ‖y‖)) hclosed ?_
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hxr : ‖x‖ ≤ R
      · exact le_trans hxr (le_max_left _ _)
      · have := hu_out x (le_of_not_ge hxr)
        rw [hx] at this
        rw [← this]; exact le_max_right _ _
    -- Cover compact fiber by { (hloc x).source | x ∈ fiber }
    obtain ⟨t, ht_cov⟩ := hfib_compact.elim_finite_subcover
      (fun x : Fin n → ℝ => (hloc x).source) (fun x => (hloc x).open_source)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hloc_mem x⟩)
    -- Every x ∈ fiber lies in some (hloc z).source (z ∈ t); on (hloc z).source, u is injective so at most one point maps to y!
    have hsub_fin : u ⁻¹' {y} ⊆ ↑(t.biUnion fun z =>
        if hz : y ∈ (hloc z).target then {(hloc z).symm y} else ∅) := by
      intro x hx
      have hx_cov := ht_cov hx
      simp only [Set.mem_iUnion] at hx_cov
      obtain ⟨z, hzt, hxz⟩ := hx_cov
      have hy_tgt : y ∈ (hloc z).target := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        rw [← hx, ← hloc_coe z x]
        exact (hloc z).map_source hxz
      have hx_eq : x = (hloc z).symm y := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        rw [← hx, ← hloc_coe z x]
        exact ((hloc z).left_inv hxz).symm
      rw [Finset.coe_biUnion]
      refine Set.mem_iUnion₂.mpr ⟨z, hzt, ?_⟩
      simp [hy_tgt, hx_eq]
    exact (Finset.finite_toSet _).subset hsub_fin
  -- Step 5: Fiber cardinality N(y) is locally constant
  let N : (Fin n → ℝ) → ℕ := fun y => (hfib_finite y).toFinset.card
  have hN_local : ∀ y, ∀ᶠ z in 𝓝 y, N z = N y := by
    intro y
    let Fy : Finset (Fin n → ℝ) := (hfib_finite y).toFinset
    -- Choose pairwise disjoint open neighborhoods V x ⊆ (hloc x).source for x ∈ Fy
    have hex_V : ∀ x ∈ Fy, ∃ r > 0, Metric.ball x r ⊆ (hloc x).source ∧
        ∀ x' ∈ Fy, x' ≠ x → 2 * r ≤ dist x x' := by
      intro x hx
      obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp (hloc x).open_source x (hloc_mem x)
      by_cases hother : (Fy.erase x).Nonempty
      · let r2 : ℝ := ((Fy.erase x).image (fun x' => dist x x')).min' (hother.image (fun x' => dist x x'))
        have hr2_pos : 0 < r2 := by
          obtain ⟨x', hx', heq⟩ := Finset.mem_image.mp (Finset.min'_mem ((Fy.erase x).image (fun x' => dist x x')) (hother.image (fun x' => dist x x')))
          dsimp only [r2]
          rw [← heq]
          exact dist_pos.mpr (Finset.mem_erase.mp hx').1.symm
        refine ⟨min r1 (r2 / 3), lt_min hr1_pos (by linarith),
          (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub, fun x' hx' hne => ?_⟩
        have hmem : dist x x' ∈ (Fy.erase x).image (fun x' => dist x x') :=
          Finset.mem_image.mpr ⟨x', Finset.mem_erase.mpr ⟨hne, hx'⟩, rfl⟩
        have hle : r2 ≤ dist x x' := Finset.min'_le _ _ hmem
        have hmin : min r1 (r2 / 3) ≤ r2 / 3 := min_le_right _ _
        linarith
      · refine ⟨r1, hr1_pos, hr1_sub, fun x' hx' hne => ?_⟩
        exact absurd ⟨x', Finset.mem_erase.mpr ⟨hne, hx'⟩⟩ hother
    choose rV hrV_pos hrV_sub hrV_sep using hex_V
    let V : (x : Fin n → ℝ) → x ∈ Fy → Set (Fin n → ℝ) := fun x hx => Metric.ball x (rV x hx)
    have hV_open : ∀ x hx, IsOpen (V x hx) := fun _ _ => Metric.isOpen_ball
    have hV_disj : ∀ x₁ hx₁ x₂ hx₂, x₁ ≠ x₂ → Disjoint (V x₁ hx₁) (V x₂ hx₂) := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Set.disjoint_left]
      intro w hw1 hw2
      rw [Metric.mem_ball] at hw1 hw2
      have h1 := hrV_sep x₁ hx₁ x₂ hx₂ hne.symm
      have h2 := hrV_sep x₂ hx₂ x₁ hx₁ hne
      have htri : dist x₁ x₂ ≤ dist x₁ w + dist w x₂ := dist_triangle x₁ w x₂
      rw [dist_comm x₁ w] at htri
      rw [dist_comm x₂ x₁] at h2
      linarith
    -- Open image W x = hloc x '' V x contains y
    let W : (x : Fin n → ℝ) → x ∈ Fy → Set (Fin n → ℝ) := fun x hx => (hloc x) '' V x hx
    have hW_open : ∀ x hx, IsOpen (W x hx) := fun x hx =>
      (hloc x).isOpen_image_of_subset_source (hV_open x hx) (hrV_sub x hx)
    have hy_W : ∀ x hx, y ∈ W x hx := fun x hx => by
      have hux : u x = y := by
        have := (hfib_finite y).mem_toFinset.mp hx
        simpa using this
      exact ⟨x, Metric.mem_ball_self (hrV_pos x hx), hux⟩
    let unionV : Set (Fin n → ℝ) := ⋃ (x : Fin n → ℝ) (hx : x ∈ Fy), V x hx
    have hunionV_open : IsOpen unionV := isOpen_iUnion fun x => isOpen_iUnion fun hx => hV_open x hx
    let W' : Set (Fin n → ℝ) := (⋂ (x : Fin n → ℝ) (hx : x ∈ Fy), W x hx) \ (u '' unionVᶜ)
    have hW'_open : IsOpen W' := by
      refine IsOpen.sdiff ?_ (hu_closed _ hunionV_open.isClosed_compl)
      have heq : (⋂ (x : Fin n → ℝ) (hx : x ∈ Fy), W x hx) =
          ⋂ x ∈ Fy, if hx : x ∈ Fy then W x hx else Set.univ := by
        ext z
        simp only [Set.mem_iInter]
        exact ⟨fun h i hi => by rw [dif_pos hi]; exact h i hi,
               fun h i hi => by have := h i hi; rwa [dif_pos hi] at this⟩
      rw [heq]
      exact isOpen_biInter_finset fun x hx => by rw [dif_pos hx]; exact hW_open x hx
    have hy_W' : y ∈ W' := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_iInter]; exact hy_W
      · rintro ⟨x, hx_not, hux⟩
        have hxFy : x ∈ Fy := (hfib_finite y).mem_toFinset.mpr hux
        exact hx_not (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxFy, Metric.mem_ball_self (hrV_pos x hxFy)⟩⟩)
    filter_upwards [hW'_open.mem_nhds hy_W'] with z hzW'
    -- Show N z = Fy.card via bijection x ∈ Fy ↦ (hloc x).symm z ∈ (hfib_finite z).toFinset
    have hbij : Finset.card (hfib_finite z).toFinset = Fy.card := by
      symm
      refine Finset.card_bij (fun x hx => (hloc x).symm z) ?_ ?_ ?_
      · intro x hx
        have hzW : z ∈ W x hx := by
          have := hzW'.1; simp only [Set.mem_iInter] at this; exact this x hx
        obtain ⟨w, hwV, hwz⟩ := hzW
        have hws : w ∈ (hloc x).source := hrV_sub x hx hwV
        have hsym : (hloc x).symm z = w := by rw [← hwz]; exact (hloc x).left_inv hws
        rw [(hfib_finite z).mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, hsym]
        exact hwz
      · intro x₁ hx₁ x₂ hx₂ heq
        by_contra hne
        have hzW1 : z ∈ W x₁ hx₁ := by have := hzW'.1; simp only [Set.mem_iInter] at this; exact this x₁ hx₁
        have hzW2 : z ∈ W x₂ hx₂ := by have := hzW'.1; simp only [Set.mem_iInter] at this; exact this x₂ hx₂
        obtain ⟨w₁, hw1V, hw1z⟩ := hzW1
        obtain ⟨w₂, hw2V, hw2z⟩ := hzW2
        have hs1 : (hloc x₁).symm z = w₁ := by rw [← hw1z]; exact (hloc x₁).left_inv (hrV_sub x₁ hx₁ hw1V)
        have hs2 : (hloc x₂).symm z = w₂ := by rw [← hw2z]; exact (hloc x₂).left_inv (hrV_sub x₂ hx₂ hw2V)
        rw [hs1, hs2] at heq
        subst heq
        exact Set.disjoint_left.mp (hV_disj x₁ hx₁ x₂ hx₂ hne) hw1V hw2V
      · intro w hw
        rw [(hfib_finite z).mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hw
        have hw_in : w ∈ unionV := by
          by_contra hnot
          exact hzW'.2 ⟨w, hnot, hw⟩
        simp only [unionV, Set.mem_iUnion] at hw_in
        obtain ⟨x, hxFy, hwV⟩ := hw_in
        refine ⟨x, hxFy, ?_⟩
        rw [← hw, ← hloc_coe x w]
        exact (hloc x).left_inv (hrV_sub x hxFy hwV)
    exact hbij
  -- Step 6: Since ℝ^n is connected, N is constant
  have hN_const : ∀ y₁ y₂, N y₁ = N y₂ := by
    intro y₁ y₂
    let S : Set (Fin n → ℝ) := { z | N z = N y₂ }
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [hN_local z] with w hw
      exact hw.trans hz
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [hN_local z] with w hw
      intro hcontra
      exact hz (hw.symm.trans hcontra)
    have hS_univ : S = Set.univ :=
      isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨y₂, rfl⟩)
    have : y₁ ∈ S := by rw [hS_univ]; trivial
    exact this
  -- Step 7: Pick y₀ with ‖y₀‖ > Mu ≥ R; then u⁻¹ {y₀} = {y₀}, so N y₀ = 1
  let y₀ : Fin n → ℝ := fun _ => Mu + 1
  have hy₀_norm : Mu + 1 ≤ ‖y₀‖ := by
    have h1 := norm_le_pi_norm y₀ ⟨0, by omega⟩
    have hpos : 0 ≤ Mu + 1 := by positivity [le_max_right Mu0 R]
    simpa [y₀, Real.norm_eq_abs, abs_of_nonneg hpos] using h1
  have hy₀_fib : u ⁻¹' {y₀} = {y₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hux
      by_cases hxr : ‖x‖ ≤ R
      · exfalso
        have hle := hu_bound_ball x hxr
        rw [hux] at hle
        linarith
      · have heq := hu_out x (le_of_not_ge hxr)
        rw [← heq, hux]
    · rintro rfl
      exact hu_out y₀ (by linarith [le_max_right Mu0 R])
  have hN_one : ∀ y, N y = 1 := by
    intro y
    rw [hN_const y y₀]
    dsimp only [N]
    have hfin_eq : (hfib_finite y₀).toFinset = {y₀} := by
      ext x; simp [hy₀_fib]
    rw [hfin_eq, Finset.card_singleton]
  -- Step 8: u is bijective and its inverse is C^∞
  have hbij : Function.Bijective u := by
    constructor
    · intro x₁ x₂ heq
      have hcard := hN_one (u x₁)
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have h1 : x₁ ∈ (hfib_finite (u x₁)).toFinset := (hfib_finite (u x₁)).mem_toFinset.mpr rfl
      have h2 : x₂ ∈ (hfib_finite (u x₁)).toFinset := (hfib_finite (u x₁)).mem_toFinset.mpr heq.symm
      rw [hz, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    · intro y
      have hcard := hN_one y
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hmem : x ∈ (hfib_finite y).toFinset := by rw [hx]; exact Finset.mem_singleton_self x
      exact ⟨x, (hfib_finite y).mem_toFinset.mp hmem⟩
  let e : (Fin n → ℝ) ≃ (Fin n → ℝ) := Equiv.ofBijective u hbij
  have he_apply : ∀ x, e x = u x := fun _ => rfl
  have he_symm_smooth : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hux : u x = y := e.apply_symm_apply y
    have hmem_tgt : y ∈ (hloc x).target := by
      rw [← hux, ← hloc_coe x x]
      exact (hloc x).map_source (hloc_mem x)
    have hev : e.symm =ᶠ[𝓝 y] (hloc x).symm := by
      filter_upwards [(hloc x).open_target.mem_nhds hmem_tgt] with z hz
      have h1 : u ((hloc x).symm z) = z := (hloc x).right_inv hz
      have h2 : u (e.symm z) = z := e.apply_symm_apply z
      exact hbij.1 (h2.trans h1.symm)
    have hsmooth_at : ContDiffAt ℝ (⊤ : ℕ∞) (hloc x).symm y := by
      rw [← hux]; exact hloc_symm_smooth x
    exact hsmooth_at.congr_of_eventuallyEq hev
  exact ⟨e, he_apply, hu, he_symm_smooth⟩

/-! ### Main Theorem 1.2 (Sharpness of `K_n = 1 + √(n - 1)`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2** (Paper: Theorem `lower`): For `n ≥ 2`, open nonempty `Ω ⊆ ℝ^n`, and
`κ < K_n = 1 + √(n - 1)`, there is a `C^∞` diffeomorphism `u` of `ℝ^n` onto itself with
`det ∇u > 0` everywhere and `u(x) = x` outside a compact subset of `Ω` such that
`κ ∫_Ω dist²(∇u, SO(n)) < ∫_Ω |∇u - I|²`. -/
theorem theorem_1_2 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {κ : ℝ} (hκ : κ < KConst n) :
    ∃ u : (Fin n → ℝ) ≃ (Fin n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      ContDiff ℝ (⊤ : ℕ∞) u.symm ∧
      (∀ x, 0 < (jac u x).det) ∧
      HasCompactSupport (fun x => u x - x) ∧
      tsupport (fun x => u x - x) ⊆ Ω ∧
      κ * ∫ x in Ω, distSOSq (jac u x) < ∫ x in Ω, frobNormSq (jac u x - 1) := by
  -- Work with κ' = max κ 0 < KConst n so κ' ≥ 0
  set κ' : ℝ := max κ 0
  have hκ'_nn : 0 ≤ κ' := le_max_right κ 0
  have hκ'_ge : κ ≤ κ' := le_max_left κ 0
  have hK_pos : 0 < KConst n := by unfold KConst; linarith [qConst_pos hn]
  have hκ'_lt : κ' < KConst n := max_lt hκ hK_pos
  have hgap0 : 0 < 2 * (KConst n - κ') := by linarith
  -- Choose 0 < δ < 1 small enough that 2*(1+q) - 2δ - κ'*(1 + (1+δ)^2) > 0
  -- Note: 2*(1+q) - 2δ - κ'*(1 + (1+δ)^2) = 2*(K_n - κ') - δ*(2 + 2κ' + κ'δ) ≥ 2*(K_n - κ') - δ*(2 + 3κ')
  let δ : ℝ := min (1 / 2) ((KConst n - κ') / (2 + 3 * κ'))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let c₁ : ℝ := 2 * (1 + qConst n) - 2 * δ - κ' * (1 + (1 + δ) ^ 2)
  have hc₁_pos : 0 < c₁ := by
    have hδ_le : δ ≤ (KConst n - κ') / (2 + 3 * κ') := min_le_right _ _
    have hdenom : 0 < 2 + 3 * κ' := by linarith
    have hmul : δ * (2 + 3 * κ') ≤ KConst n - κ' := (le_div_iff₀ hdenom).mp hδ_le
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    dsimp [c₁, KConst] at *
    nlinarith
  -- Choose 0 < t < 1 small enough that (t / (1 - t)) * (α^2 + (1-δ)^2) * κ' < c₁ / 2
  let V : ℝ := (alphaConst n) ^ 2 + (1 - δ) ^ 2
  have hV_pos : 0 < V := by
    have hα := alphaConst_pos hn
    positivity
  let t : ℝ := min (1 / 2) (c₁ / (4 * (κ' * V + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hc₁_pos (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bound : κ' * (t / (1 - t)) * V < c₁ / 2 := by
    have h1 : t ≤ c₁ / (4 * (κ' * V + 1)) := min_le_right _ _
    have h2 : 1 / 2 ≤ 1 - t := by linarith
    have h3 : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h4 : 0 < 4 * (κ' * V + 1) := by positivity
    have h5 : t * (4 * (κ' * V + 1)) ≤ c₁ := (le_div_iff₀ h4).mp h1
    have h6 : κ' * (t / (1 - t)) * V ≤ κ' * (2 * t) * V := by
      have hκV : 0 ≤ κ' * V := mul_nonneg hκ'_nn (le_of_lt hV_pos)
      calc κ' * (t / (1 - t)) * V = (κ' * V) * (t / (1 - t)) := by ring
        _ ≤ (κ' * V) * (2 * t) := mul_le_mul_of_nonneg_left h3 hκV
        _ = κ' * (2 * t) * V := by ring
    nlinarith
  -- Get the laminate from Lemma 3.3
  obtain ⟨B, leaves, hLam, hleaves_sum, hB_dist, hleaves_prop⟩ :=
    exists_rigidity_laminate hn hδ0 hδ1 ht0 ht1
  let L : List (ℝ × Matrix (Fin n) (Fin n) ℝ) := (1 - t, B) :: leaves
  let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun G => frobNormSq (G - 1) - κ' * distSOSq G
  -- Show the laminate average γ = ∑ i, w_i * f(G_i) is strictly positive
  let γ : ℝ := ∑ i : Fin L.length, (L.get i).1 * f (L.get i).2
  have hγ_pos : 0 < γ := by
    have hγ_list : γ = (L.map fun p => p.1 * f p.2).sum :=
      sum_fin_list_get L (fun p => p.1 * f p.2)
    rw [hγ_list]
    simp only [L, List.map_cons, List.sum_cons]
    have hB_term : -((t ^ 2 / (1 - t)) * κ' * V) ≤ (1 - t) * f B := by
      have hfB : -(κ' * ((t / (1 - t)) ^ 2 * V)) ≤ f B := by
        dsimp only [f]
        have hnn : 0 ≤ frobNormSq (B - 1) := frobNormSq_nonneg _
        nlinarith [hB_dist]
      have h1 : (1 - t) * (-(κ' * ((t / (1 - t)) ^ 2 * V))) = -((t ^ 2 / (1 - t)) * κ' * V) := by
        have hne : 1 - t ≠ 0 := by linarith
        field_simp [hne]
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hfB (by linarith)
    have hleaves_term : t * c₁ ≤ (leaves.map fun p => p.1 * f p.2).sum := by
      have hw_pos : ∀ p ∈ leaves, 0 < p.1 := fun p hp =>
        hLam.weights_pos p (List.mem_cons_of_mem _ hp)
      have hstep : ∀ (ls : List (ℝ × Matrix (Fin n) (Fin n) ℝ)),
          (∀ p ∈ ls, 0 < p.1) →
          (∀ p ∈ ls, c₁ ≤ f p.2) →
          (ls.map Prod.fst).sum * c₁ ≤ (ls.map fun p => p.1 * f p.2).sum := by
        intro ls hpos hc
        induction ls with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp_pos := hpos p (by simp)
          have hp_c := hc p (by simp)
          have hih := ih (fun q hq => hpos q (by simp [hq])) (fun q hq => hc q (by simp [hq]))
          nlinarith
      rw [← hleaves_sum]
      refine hstep leaves hw_pos fun p hp => ?_
      have ⟨h1, h2⟩ := hleaves_prop p hp
      dsimp only [f, c₁]
      rw [h1]
      nlinarith [sq_nonneg δ]
    have hmul_t : (t ^ 2 / (1 - t)) * κ' * V = t * (κ' * (t / (1 - t)) * V) := by ring
    nlinarith
  -- Pick an open ball U with closure U ⊆ Ω
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let U : Set (Fin n → ℝ) := Metric.ball x₀ (r / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  have hU_sub : U ⊆ Ω := (Metric.ball_subset_ball (by linarith)).trans hr_sub
  have hU_fin : volume U < ⊤ := hU_bdd.measure_lt_top
  have hvolU_pos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
      ⟨x₀, by rw [hU_open.interior_eq]; exact Metric.mem_ball_self (half_pos hr_pos)⟩).ne' hU_fin.ne
  -- Apply Lemma 3.2 to L on U
  obtain ⟨M, hM_nn, hM⟩ := lemma_3_2 hLam
  let C_err : ℝ := (L.length : ℝ) * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2) + 1
  have hC_err_pos : 0 < C_err := by
    have hsum_nn : 0 ≤ ∑ i : Fin L.length, |f (L.get i).2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  let η : ℝ := γ * (volume U).toReal / (2 * C_err)
  have hη_pos : 0 < η := div_pos (mul_pos hγ_pos hvolU_pos) (by linarith)
  obtain ⟨φ, Us, hφ_smooth, hφ_supp, hφ_tsupp, hUs_open, hUs_sub, hUs_disj,
    hUs_val, hUs_vol, hφ_grad, hφ_det⟩ := hM U hU_open hU_bdd η hη_pos
  -- Build global C^∞ diffeomorphism u(x) = x + φ(x)
  let u_fun : (Fin n → ℝ) → (Fin n → ℝ) := fun x => x + φ x
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u_fun := contDiff_id.add hφ_smooth
  have hu_supp : HasCompactSupport (fun x => u_fun x - x) := by
    simpa [u_fun] using hφ_supp
  have hu_tsupp : tsupport (fun x => u_fun x - x) ⊆ Ω := by
    have : (fun x => u_fun x - x) = φ := by ext x; simp [u_fun]
    rw [this]
    exact hφ_tsupp.trans hU_sub
  have hjac_u : ∀ x, jac u_fun x = 1 + jac φ x := fun x => by
    have h := jac_add (u := fun y => y) (v := φ) (differentiableAt_id (x := x))
      ((hφ_smooth.differentiable (by simp)) x)
    rwa [jac_id] at h
  have hu_det : ∀ x, 0 < (jac u_fun x).det := by
    intro x
    by_cases hx : x ∈ U
    · rw [hjac_u x]; exact hφ_det x hx
    · have hnot : x ∉ tsupport (fun y => u_fun y - y) := by
        have : (fun y => u_fun y - y) = φ := by ext y; simp [u_fun]
        rw [this]; exact fun h => hx (hφ_tsupp h)
      rw [jac_eq_one_of_notMem_tsupport hnot, Matrix.det_one]; exact zero_lt_one
  obtain ⟨u, hu_eq, hu_diff, hu_symm_diff⟩ :=
    global_diffeo_of_det_pos_compact_supp (by omega) hu_smooth hu_supp hu_det
  have hjac_eq : ∀ x, jac u x = jac u_fun x := fun x => by
    have : (u : (Fin n → ℝ) → (Fin n → ℝ)) = u_fun := funext hu_eq
    rw [this]
  -- Evaluate the integral ∫_Ω f(jac u x) = ∫_U f(jac u x) > 0
  have hcont_f : Continuous (fun x => f (jac u_fun x)) := by
    have hc := continuous_jac (hu_smooth.of_le (by simp))
    exact (continuous_frobNormSq.comp (hc.sub continuous_const)).sub
      (continuous_const.mul (continuous_distSOSq.comp hc))
  have hcont_frob : Continuous (fun x => frobNormSq (jac u_fun x - 1)) :=
    continuous_frobNormSq.comp ((continuous_jac (hu_smooth.of_le (by simp))).sub continuous_const)
  have hcont_dist : Continuous (fun x => distSOSq (jac u_fun x)) :=
    continuous_distSOSq.comp (continuous_jac (hu_smooth.of_le (by simp)))
  have hsupp_frob : HasCompactSupport (fun x => frobNormSq (jac u_fun x - 1)) :=
    HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hsupp_dist : HasCompactSupport (fun x => distSOSq (jac u_fun x)) :=
    HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  have hint_frob : Integrable (fun x => frobNormSq (jac u_fun x - 1)) :=
    hcont_frob.integrable_of_hasCompactSupport hsupp_frob
  have hint_dist : Integrable (fun x => distSOSq (jac u_fun x)) :=
    hcont_dist.integrable_of_hasCompactSupport hsupp_dist
  have hint_f : Integrable (fun x => f (jac u_fun x)) :=
    hint_frob.sub (hint_dist.const_mul κ')
  -- Integrals on Ω equal integrals on U
  have hΩ_eq_U : ∀ g : (Fin n → ℝ) → ℝ, (∀ x ∉ U, g x = 0) →
      ∫ x in Ω, g x = ∫ x in U, g x := by
    intro g hg
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω) (f := g)
      fun x hx => hg x (fun hxU => hx (hU_sub hxU))
    have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U) (f := g) hg
    exact h1.trans h2.symm
  have hf_zero_out : ∀ x ∉ U, f (jac u_fun x) = 0 := fun x hx => by
    have hnot : x ∉ tsupport (fun y => u_fun y - y) := by
      have : (fun y => u_fun y - y) = φ := by ext y; simp [u_fun]
      rw [this]; exact fun h => hx (hφ_tsupp h)
    dsimp only [f]
    rw [jac_eq_one_of_notMem_tsupport hnot, sub_self, distSOSq_one]; simp [frobNormSq]
  have hfrob_zero_out : ∀ x ∉ U, frobNormSq (jac u_fun x - 1) = 0 := fun x hx => by
    have hnot : x ∉ tsupport (fun y => u_fun y - y) := by
      have : (fun y => u_fun y - y) = φ := by ext y; simp [u_fun]
      rw [this]; exact fun h => hx (hφ_tsupp h)
    rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hdist_zero_out : ∀ x ∉ U, distSOSq (jac u_fun x) = 0 := fun x hx => by
    have hnot : x ∉ tsupport (fun y => u_fun y - y) := by
      have : (fun y => u_fun y - y) = φ := by ext y; simp [u_fun]
      rw [this]; exact fun h => hx (hφ_tsupp h)
    rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  -- Split U into (⋃ i, Us i) ∪ E
  let unionUs : Set (Fin n → ℝ) := ⋃ i : Fin L.length, Us i
  let E : Set (Fin n → ℝ) := U \ unionUs
  have hunionUs_meas : MeasurableSet unionUs := (isOpen_iUnion hUs_open).measurableSet
  have hE_meas : MeasurableSet E := hU_open.measurableSet.diff hunionUs_meas
  have hU_eq_union : U = unionUs ∪ E := by
    ext x; simp only [E, Set.mem_union, Set.mem_diff]
    constructor
    · intro hx
      by_cases h : x ∈ unionUs
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | ⟨h, _⟩)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hUs_sub i hi
      · exact h
  have hdisj_UE : Disjoint unionUs E := Set.disjoint_left.mpr fun _ hx hmem => hmem.2 hx
  have hint_U : ∫ x in U, f (jac u_fun x) =
      (∑ i : Fin L.length, f (L.get i).2 * (volume (Us i)).toReal) + ∫ x in E, f (jac u_fun x) := by
    rw [hU_eq_union, setIntegral_union hdisj_UE hE_meas hint_f.integrableOn hint_f.integrableOn]
    congr 1
    -- Integral over disjoint union ⋃ i, Us i
    have hsum_int : ∫ x in unionUs, f (jac u_fun x) = ∑ i : Fin L.length, ∫ x in Us i, f (jac u_fun x) := by
      have h1 : unionUs = ⋃ i ∈ (Finset.univ : Finset (Fin L.length)), Us i := by simp [unionUs]
      rw [h1, integral_biUnion_finset Finset.univ (fun i _ => (hUs_open i).measurableSet)
        (fun i _ j _ hne => hUs_disj hne) (fun i _ => hint_f.integrableOn)]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr : ∫ x in Us i, f (jac u_fun x) = ∫ _x in Us i, f (L.get i).2 := by
      refine setIntegral_congr_fun (hUs_open i).measurableSet fun x hx => ?_
      rw [hjac_u x, hUs_val i x hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  -- Measure estimates: |E| ≤ L.length * η and ||Us i| - w_i |U|| ≤ L.length * η
  have hsum_w : ∑ i : Fin L.length, (L.get i).1 = 1 := by
    rw [sum_fin_list_get L Prod.fst]
    exact hLam.sum_weights
  have hvol_union : (volume unionUs).toReal = ∑ i : Fin L.length, (volume (Us i)).toReal := by
    have h1 : volume unionUs = ∑ i : Fin L.length, volume (Us i) := by
      have : unionUs = ⋃ i ∈ (Finset.univ : Finset (Fin L.length)), Us i := by simp [unionUs]
      rw [this, measure_biUnion_finset (fun i _ j _ hne => hUs_disj hne) fun i _ => (hUs_open i).measurableSet]
    rw [h1, ENNReal.toReal_sum fun i _ => (lt_of_le_of_lt (measure_mono (hUs_sub i)) hU_fin).ne]
  have hvol_U_split : (volume U).toReal = (volume unionUs).toReal + (volume E).toReal := by
    have h1 : volume U = volume unionUs + volume E := by
      rw [hU_eq_union, measure_union hdisj_UE hE_meas]
    have hfin1 : volume unionUs ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.iUnion_subset hUs_sub)) hU_fin).ne
    have hfin2 : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.diff_subset) hU_fin).ne
    rw [h1, ENNReal.toReal_add hfin1 hfin2]
  have hvol_E_le : (volume E).toReal ≤ (L.length : ℝ) * η := by
    have hsum_lb : (volume U).toReal - (L.length : ℝ) * η ≤ ∑ i : Fin L.length, (volume (Us i)).toReal := by
      calc (volume U).toReal - (L.length : ℝ) * η
          = (∑ i : Fin L.length, (L.get i).1) * (volume U).toReal - ∑ _i : Fin L.length, η := by
            rw [hsum_w, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i : Fin L.length, ((L.get i).1 * (volume U).toReal - η) := by
            rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin L.length, (volume (Us i)).toReal := Finset.sum_le_sum fun i _ => hUs_vol i
    linarith
  have hvol_diff : ∀ i : Fin L.length, |(volume (Us i)).toReal - (L.get i).1 * (volume U).toReal| ≤
      (L.length : ℝ) * η := by
    intro i
    rw [abs_le]
    constructor
    · have h1 := hUs_vol i
      have hlen1 : (1 : ℝ) ≤ (L.length : ℝ) := by simp [L]
      nlinarith
    · -- (volume (Us i)).toReal ≤ (volume U).toReal - ∑_{j ≠ i} (volume (Us j)).toReal
      have hother : (1 - (L.get i).1) * (volume U).toReal - ((L.length : ℝ) - 1) * η ≤
          ∑ j ∈ Finset.univ.erase i, (volume (Us j)).toReal := by
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (L.get j).1 = 1 - (L.get i).1 := by
          have := Finset.add_sum_erase Finset.univ (fun j : Fin L.length => (L.get j).1) (Finset.mem_univ i)
          linarith
        have hcard_er : ((Finset.univ.erase i).card : ℝ) = (L.length : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by simp [L] : 1 ≤ L.length), Nat.cast_one]
        calc (1 - (L.get i).1) * (volume U).toReal - ((L.length : ℝ) - 1) * η
            = (∑ j ∈ Finset.univ.erase i, (L.get j).1) * (volume U).toReal -
                ∑ _j ∈ Finset.univ.erase i, η := by
              rw [hsum_er, Finset.sum_const, nsmul_eq_mul, hcard_er]
          _ = ∑ j ∈ Finset.univ.erase i, ((L.get j).1 * (volume U).toReal - η) := by
              rw [Finset.sum_mul, Finset.sum_sub_distrib]
          _ ≤ ∑ j ∈ Finset.univ.erase i, (volume (Us j)).toReal := Finset.sum_le_sum fun j _ => hUs_vol j
      have hsplit_sum := Finset.add_sum_erase Finset.univ (fun j : Fin L.length => (volume (Us j)).toReal) (Finset.mem_univ i)
      have hEnn : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
      linarith
  -- Lower bound on ∫_E f(jac u_fun x) ≥ -κ' * M^2 * |E|
  have hint_E_lb : -(κ' * M ^ 2 * ((L.length : ℝ) * η)) ≤ ∫ x in E, f (jac u_fun x) := by
    have hpw : ∀ x, -(κ' * M ^ 2) ≤ f (jac u_fun x) := by
      intro x
      dsimp only [f]
      have hdist_le : distSOSq (jac u_fun x) ≤ M ^ 2 := by
        have h1 : distSOSq (jac u_fun x) ≤ frobNormSq (jac u_fun x - 1) :=
          distSOSq_le_frobNormSq (jac u_fun x) 1
        have h2 : jac u_fun x - 1 = jac φ x := by rw [hjac_u x]; abel
        rw [h2, ← frobNorm_sq] at h1
        exact le_trans h1 (pow_le_pow_left₀ (frobNorm_nonneg _) (hφ_grad x) 2)
      have hnn : 0 ≤ frobNormSq (jac u_fun x - 1) := frobNormSq_nonneg _
      nlinarith
    have hE_fin : volume E < ⊤ := lt_of_le_of_lt (measure_mono Set.diff_subset) hU_fin
    have hconst_int : IntegrableOn (fun _ : Fin n → ℝ => -(κ' * M ^ 2)) E volume :=
      integrableOn_const (hs := hE_fin.ne)
    have hmono : ∫ _x in E, -(κ' * M ^ 2) ≤ ∫ x in E, f (jac u_fun x) :=
      setIntegral_mono_on hconst_int hint_f.integrableOn hE_meas fun x _ => hpw x
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hprod_le : (volume E).toReal * (κ' * M ^ 2) ≤ ((L.length : ℝ) * η) * (κ' * M ^ 2) :=
      mul_le_mul_of_nonneg_right hvol_E_le (by positivity)
    linarith
  -- Lower bound on ∑ i, f(G_i) * |Us i|
  have hsum_lb : γ * (volume U).toReal - (L.length : ℝ) * η * (∑ i : Fin L.length, |f (L.get i).2|) ≤
      ∑ i : Fin L.length, f (L.get i).2 * (volume (Us i)).toReal := by
    have h1 : γ * (volume U).toReal - ∑ i : Fin L.length, f (L.get i).2 * (volume (Us i)).toReal =
        ∑ i : Fin L.length, f (L.get i).2 * ((L.get i).1 * (volume U).toReal - (volume (Us i)).toReal) := by
      dsimp only [γ]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have h2 : ∑ i : Fin L.length, f (L.get i).2 * ((L.get i).1 * (volume U).toReal - (volume (Us i)).toReal) ≤
        ∑ i : Fin L.length, |f (L.get i).2| * ((L.length : ℝ) * η) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have habs : |(L.get i).1 * (volume U).toReal - (volume (Us i)).toReal| ≤ (L.length : ℝ) * η := by
        rw [abs_sub_comm]; exact hvol_diff i
      calc f (L.get i).2 * ((L.get i).1 * (volume U).toReal - (volume (Us i)).toReal)
          ≤ |f (L.get i).2 * ((L.get i).1 * (volume U).toReal - (volume (Us i)).toReal)| := le_abs_self _
        _ = |f (L.get i).2| * |(L.get i).1 * (volume U).toReal - (volume (Us i)).toReal| := abs_mul _ _
        _ ≤ |f (L.get i).2| * ((L.length : ℝ) * η) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    rw [← Finset.sum_mul] at h2
    linarith
  -- Combine to get ∫_U f(jac u_fun x) > 0
  have hint_pos : 0 < ∫ x in U, f (jac u_fun x) := by
    have herr : (L.length : ℝ) * η * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2) <
        γ * (volume U).toReal := by
      have h1 : (L.length : ℝ) * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2) < C_err := by
        dsimp [C_err]; linarith
      have h2 : η * C_err = γ * (volume U).toReal / 2 := by
        dsimp [η]; field_simp [ne_of_gt hC_err_pos]
      have h3 : (L.length : ℝ) * η * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2) =
          η * ((L.length : ℝ) * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2)) := by ring
      rw [h3]
      have h4 : η * ((L.length : ℝ) * ((∑ i : Fin L.length, |f (L.get i).2|) + κ' * M ^ 2)) < η * C_err :=
        mul_lt_mul_of_pos_left h1 hη_pos
      linarith [mul_pos hγ_pos hvolU_pos]
    linarith
  -- Conclude κ * ∫_Ω dist²(∇u, SO(n)) < ∫_Ω |∇u - I|²
  have hfinal : κ * ∫ x in Ω, distSOSq (jac u x) < ∫ x in Ω, frobNormSq (jac u x - 1) := by
    simp_rw [hjac_eq]
    rw [hΩ_eq_U _ hfrob_zero_out, hΩ_eq_U _ hdist_zero_out]
    have hsplit : ∫ x in U, f (jac u_fun x) =
        (∫ x in U, frobNormSq (jac u_fun x - 1)) - κ' * (∫ x in U, distSOSq (jac u_fun x)) := by
      dsimp only [f]
      rw [integral_sub hint_frob.integrableOn (hint_dist.integrableOn.const_mul κ'), integral_const_mul]
    have hdist_nn : 0 ≤ ∫ x in U, distSOSq (jac u_fun x) :=
      setIntegral_nonneg hU_open.measurableSet fun x _ => sq_nonneg _
    have hκ_le : κ * ∫ x in U, distSOSq (jac u_fun x) ≤ κ' * ∫ x in U, distSOSq (jac u_fun x) :=
      mul_le_mul_of_nonneg_right hκ'_ge hdist_nn
    linarith
  refine ⟨u, hu_diff, hu_symm_diff, ?_, ?_, ?_, hfinal⟩
  · intro x; rw [hjac_eq x]; exact hu_det x
  · simpa [hu_eq] using hu_supp
  · simpa [hu_eq] using hu_tsupp

/-! ### Corollary 1.3 (Lower bound on the best constant for bounded domains and `ℝ^n`) -/

/-- For any `C^1` map `u` with `u - id` compactly supported in a bounded open set `Ω`,
`R = I` minimizes `∫_Ω |∇u - R|²` over all `R ∈ SO(n)`. -/
lemma integral_frobNormSq_sub_ge_one {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : (Fin n → ℝ) → (Fin n → ℝ)} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport (fun x => u x - x))
    (hsub : tsupport (fun x => u x - x) ⊆ Ω)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∫ x in Ω, frobNormSq (jac u x - 1) ≤ ∫ x in Ω, frobNormSq (jac u x - R.1) := by
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => u x - x
  have hφ_diff : ContDiff ℝ 1 φ := hu.sub contDiff_id
  have hjacφ : ∀ x, jac u x - 1 = jac φ x := fun x => by
    have := jac_sub (u := u) (v := fun y => y) ((hu.differentiable one_ne_zero) x)
      (differentiableAt_id (x := x))
    rw [jac_id] at this; exact this.symm
  -- Pointwise: |∇u - R|² = |∇φ|² + 2 tr((I - R)ᵀ ∇φ) + |I - R|²
  have hpw : ∀ x, frobNormSq (jac u x - R.1) =
      frobNormSq (jac u x - 1) + 2 * ((1 - R.1)ᵀ * jac φ x).trace + frobNormSq (1 - R.1) := by
    intro x
    have hsplit : jac u x - R.1 = jac φ x - (R.1 - 1) := by rw [← hjacφ x]; abel
    rw [hsplit, frobNormSq_sub_eq]
    have htr : ((R.1 - 1)ᵀ * jac φ x).trace = -((1 - R.1)ᵀ * jac φ x).trace := by
      have : (R.1 - 1)ᵀ = -(1 - R.1)ᵀ := by rw [← Matrix.transpose_neg, neg_sub]
      rw [this, Matrix.neg_mul, Matrix.trace_neg]
    have hnorm : frobNormSq (R.1 - 1) = frobNormSq (1 - R.1) := by
      unfold frobNormSq; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply]; ring
    rw [htr, hnorm, ← hjacφ x]; ring
  -- ∫_Ω tr((I - R)ᵀ ∇φ) = 0
  have hcross : ∫ x in Ω, ((1 - R.1)ᵀ * jac φ x).trace = 0 := by
    have hzero_out : ∀ x ∉ Ω, ((1 - R.1)ᵀ * jac φ x).trace = 0 := fun x hx => by
      have hnot : x ∉ tsupport φ := fun h => hx (hsub h)
      have h0 : jac φ x = 0 := by rw [← hjacφ x, jac_eq_one_of_notMem_tsupport hnot, sub_self]
      rw [h0, Matrix.mul_zero, Matrix.trace_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hexp : ∀ x, ((1 - R.1)ᵀ * jac φ x).trace =
        ∑ p : Fin n × Fin n, (1 - R.1) p.2 p.1 * pderiv (fun y => φ y p.2) p.1 x := by
      intro x
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [jac_apply ((hφ_diff.differentiable one_ne_zero) x) i j]
    simp_rw [hexp]
    have hint_p : ∀ p : Fin n × Fin n,
        Integrable (fun x => (1 - R.1) p.2 p.1 * pderiv (fun y => φ y p.2) p.1 x) := fun p => by
      have hi_diff : ContDiff ℝ 1 (fun y => φ y p.2) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.2).contDiff.comp hφ_diff
      have hi_supp : HasCompactSupport (fun y => φ y p.2) :=
        hsupp.comp_left (g := fun v : Fin n → ℝ => v p.2) rfl
      exact ((continuous_pderiv hi_diff p.1).integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv hi_supp p.1)).const_mul _
    -- Sum of integrals = 0
    have hsum_int : ∀ (s : Finset (Fin n × Fin n)),
        ∫ x, ∑ p ∈ s, (1 - R.1) p.2 p.1 * pderiv (fun y => φ y p.2) p.1 x =
        ∑ p ∈ s, ∫ x, (1 - R.1) p.2 p.1 * pderiv (fun y => φ y p.2) p.1 x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : Integrable (fun x => ∑ p ∈ s, (1 - R.1) p.2 p.1 * pderiv (fun y => φ y p.2) p.1 x) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]; exact (hint_p b).add iht
        rw [integral_add (hint_p a) hs_int, ih]
    rw [hsum_int]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_const_mul]
    have hi_diff : ContDiff ℝ 1 (fun y => φ y p.2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.2).contDiff.comp hφ_diff
    have hi_supp : HasCompactSupport (fun y => φ y p.2) :=
      hsupp.comp_left (g := fun v : Fin n → ℝ => v p.2) rfl
    rw [integral_pderiv_eq_zero hi_diff hi_supp p.1, mul_zero]
  have hΩ_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have hcont_frob : Continuous (fun x => frobNormSq (jac u x - 1)) :=
    continuous_frobNormSq.comp ((continuous_jac hu).sub continuous_const)
  have hsupp_frob : HasCompactSupport (fun x => frobNormSq (jac u x - 1)) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hint_frob : IntegrableOn (fun x => frobNormSq (jac u x - 1)) Ω volume :=
    (hcont_frob.integrable_of_hasCompactSupport hsupp_frob).integrableOn
  have hcont_tr : Continuous (fun x => ((1 - R.1)ᵀ * jac φ x).trace) := by
    have h := continuous_jac hφ_diff
    have hmul : Continuous (fun x => (1 - R.1)ᵀ * jac φ x) := continuous_const.matrix_mul h
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hsupp_tr : HasCompactSupport (fun x => ((1 - R.1)ᵀ * jac φ x).trace) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      have h0 : jac φ x = 0 := by rw [← hjacφ x, jac_eq_one_of_notMem_tsupport hnot, sub_self]
      rw [h0, Matrix.mul_zero, Matrix.trace_zero]
  have hint_tr : IntegrableOn (fun x => 2 * ((1 - R.1)ᵀ * jac φ x).trace) Ω volume :=
    ((hcont_tr.integrable_of_hasCompactSupport hsupp_tr).const_mul 2).integrableOn
  have hint_const : IntegrableOn (fun _ : Fin n → ℝ => frobNormSq (1 - R.1)) Ω volume :=
    integrableOn_const (hs := hΩ_fin.ne)
  have hEq : ∫ x in Ω, frobNormSq (jac u x - R.1) =
      (∫ x in Ω, frobNormSq (jac u x - 1)) +
        2 * (∫ x in Ω, ((1 - R.1)ᵀ * jac φ x).trace) +
        (volume Ω).toReal * frobNormSq (1 - R.1) := by
    simp_rw [hpw]
    have hadd1 : IntegrableOn (fun x => frobNormSq (jac u x - 1) + 2 * ((1 - R.1)ᵀ * jac φ x).trace) Ω volume :=
      hint_frob.add hint_tr
    rw [integral_add hadd1 hint_const, integral_add hint_frob hint_tr,
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
  rw [hEq, hcross, mul_zero, add_zero]
  have hnn : 0 ≤ (volume Ω).toReal * frobNormSq (1 - R.1) :=
    mul_nonneg ENNReal.toReal_nonneg (frobNormSq_nonneg _)
  linarith

/-- **Corollary 1.3 (bounded open domain)**: Any rigidity constant `C` on a bounded nonempty open
set `Ω ⊆ ℝ^n` (`n ≥ 2`) satisfies `1 + √(n - 1) ≤ C`. -/
theorem corollary_1_3_bounded {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {C : ℝ}
    (hC : ∀ u : (Fin n → ℝ) ≃ (Fin n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) u.symm →
      (∀ x, 0 < (jac u x).det) →
      HasCompactSupport (fun x => u x - x) →
      tsupport (fun x => u x - x) ⊆ Ω →
      ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫ x in Ω, frobNormSq (jac u x - R.1) ≤ C * ∫ x in Ω, distSOSq (jac u x)) :
    KConst n ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu_diff, hu_symm, hu_det, hu_supp, hu_sub, hstrict⟩ :=
    theorem_1_2 hn hΩ_open hΩ_ne hlt
  obtain ⟨R, hR⟩ := hC u hu_diff hu_symm hu_det hu_supp hu_sub
  have hmin := integral_frobNormSq_sub_ge_one hΩ_open hΩ_bdd (hu_diff.of_le (by simp)) hu_supp hu_sub R
  linarith

set_option maxHeartbeats 400000 in
/-- **Corollary 1.3 (whole space `ℝ^n`)**: Any rigidity constant `C` on `Ω = ℝ^n` (`n ≥ 2`)
satisfies `1 + √(n - 1) ≤ C`. -/
theorem corollary_1_3_univ {n : ℕ} (hn : 2 ≤ n) {C : ℝ}
    (hC : ∀ u : (Fin n → ℝ) ≃ (Fin n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) u.symm →
      (∀ x, 0 < (jac u x).det) →
      HasCompactSupport (fun x => u x - x) →
      ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫⁻ x, ENNReal.ofReal (frobNormSq (jac u x - R.1)) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (distSOSq (jac u x))) :
    KConst n ≤ C := by
  by_contra hlt
  push Not at hlt
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hK_pos : 0 < KConst n := by
    unfold KConst qConst
    linarith [Real.sqrt_nonneg ((n : ℝ) - 1)]
  have hC'_lt : C' < KConst n := max_lt hlt hK_pos
  obtain ⟨u, hu_diff, hu_symm, hu_det, hu_supp, _, hstrict⟩ :=
    theorem_1_2 hn isOpen_univ ⟨0, trivial⟩ hC'_lt
  obtain ⟨R, hR⟩ := hC u hu_diff hu_symm hu_det hu_supp
  -- Show R = 1, because for R ≠ 1 the LHS lintegral is ⊤ while the RHS is < ⊤
  have hcont_dist : Continuous (fun x => distSOSq (jac u x)) :=
    continuous_distSOSq.comp (continuous_jac (hu_diff.of_le (by simp)))
  have hsupp_dist : HasCompactSupport (fun x => distSOSq (jac u x)) :=
    HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, distSOSq_one]
  have hint_dist : Integrable (fun x => distSOSq (jac u x)) :=
    hcont_dist.integrable_of_hasCompactSupport hsupp_dist
  have hRHS_fin : ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (distSOSq (jac u x)) < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dist (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hR_one : R.1 = 1 := by
    by_contra hne
    have hc_pos : 0 < frobNormSq (1 - R.1) := by
      have h0 : 1 - R.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      exact lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm (mt (frobNormSq_eq_zero_iff _).mp h0))
    -- Outside compact support K = tsupport (u - id), jac u x = 1, so frobNormSq (jac u x - R) = frobNormSq (1 - R) > 0
    let K : Set (Fin n → ℝ) := tsupport (fun x => u x - x)
    have hK_meas : MeasurableSet K := (isClosed_tsupport _).measurableSet
    have hKc_meas : MeasurableSet Kᶜ := hK_meas.compl
    have hK_fin : volume K < ⊤ := hu_supp.isCompact.measure_lt_top
    have hcompl_inf : volume Kᶜ = ⊤ := by
      have huniv : volume (Set.univ : Set (Fin n → ℝ)) = ⊤ := by
        by_contra hne
        have hlt : volume (Set.univ : Set (Fin n → ℝ)) < ⊤ := lt_top_iff_ne_top.mpr hne
        let M : ℝ := (volume (Set.univ : Set (Fin n → ℝ))).toReal + 1
        have hM_pos : 0 < M := by positivity
        let box : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n =>
          if i = ⟨0, by omega⟩ then Set.Icc (0 : ℝ) M else Set.Icc (0 : ℝ) 1
        have hbox_vol : volume box = ENNReal.ofReal M := by
          rw [volume_pi_pi]
          have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [← Finset.mul_prod_erase _ _ h0]
          have h1 : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              volume (if i = ⟨0, by omega⟩ then Set.Icc (0 : ℝ) M else Set.Icc (0 : ℝ) 1) = 1 := by
            intro i hi
            rw [if_neg (Finset.ne_of_mem_erase hi), Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
          rw [Finset.prod_eq_one h1, mul_one, if_pos rfl, Real.volume_Icc, sub_zero]
        have hle : ENNReal.ofReal M ≤ volume (Set.univ : Set (Fin n → ℝ)) := by
          rw [← hbox_vol]; exact measure_mono (Set.subset_univ _)
        have hle' : M ≤ (volume (Set.univ : Set (Fin n → ℝ))).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
        linarith
      have hadd := measure_add_measure_compl (s := K) hK_meas (μ := volume)
      rw [huniv] at hadd
      by_contra hfin
      have h1 : volume K + volume Kᶜ < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hK_fin, lt_top_iff_ne_top.mpr hfin⟩
      rw [hadd] at h1
      exact lt_irrefl ⊤ h1
    have hLHS_top : ∫⁻ x, ENNReal.ofReal (frobNormSq (jac u x - R.1)) = ⊤ := by
      rw [eq_top_iff]
      have hstep1 : ⊤ = ENNReal.ofReal (frobNormSq (1 - R.1)) * volume Kᶜ := by
        rw [hcompl_inf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      have hstep2 : ENNReal.ofReal (frobNormSq (1 - R.1)) * volume Kᶜ =
          ∫⁻ _x in Kᶜ, ENNReal.ofReal (frobNormSq (1 - R.1)) := (setLIntegral_const Kᶜ _).symm
      have hstep3 : ∫⁻ _x in Kᶜ, ENNReal.ofReal (frobNormSq (1 - R.1)) ≤
          ∫⁻ x in Kᶜ, ENNReal.ofReal (frobNormSq (jac u x - R.1)) := by
        refine setLIntegral_mono' hKc_meas fun x hx => ?_
        rw [jac_eq_one_of_notMem_tsupport hx]
      have hstep4 : ∫⁻ x in Kᶜ, ENNReal.ofReal (frobNormSq (jac u x - R.1)) ≤
          ∫⁻ x, ENNReal.ofReal (frobNormSq (jac u x - R.1)) :=
        setLIntegral_le_lintegral Kᶜ _
      exact (hstep1.trans hstep2).le.trans (hstep3.trans hstep4)
    rw [hLHS_top] at hR
    exact not_lt_of_ge hR hRHS_fin
  rw [hR_one] at hR
  have hcont_frob : Continuous (fun x => frobNormSq (jac u x - 1)) :=
    continuous_frobNormSq.comp ((continuous_jac (hu_diff.of_le (by simp))).sub continuous_const)
  have hsupp_frob : HasCompactSupport (fun x => frobNormSq (jac u x - 1)) :=
    HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => by
      by_contra hnot; apply hx; dsimp only
      rw [jac_eq_one_of_notMem_tsupport hnot, sub_self]; simp [frobNormSq]
  have hint_frob : Integrable (fun x => frobNormSq (jac u x - 1)) :=
    hcont_frob.integrable_of_hasCompactSupport hsupp_frob
  have hlhs_eq : ENNReal.ofReal (∫ x, frobNormSq (jac u x - 1)) =
      ∫⁻ x, ENNReal.ofReal (frobNormSq (jac u x - 1)) :=
    ofReal_integral_eq_lintegral_ofReal hint_frob (Eventually.of_forall fun _ => frobNormSq_nonneg _)
  have hrhs_eq : ENNReal.ofReal (∫ x, distSOSq (jac u x)) =
      ∫⁻ x, ENNReal.ofReal (distSOSq (jac u x)) :=
    ofReal_integral_eq_lintegral_ofReal hint_dist (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← hlhs_eq, ← hrhs_eq] at hR
  rw [Measure.restrict_univ] at hstrict
  have hdist_nn : 0 ≤ ∫ x, distSOSq (jac u x) := integral_nonneg fun _ => sq_nonneg _
  have hC'_ofReal : ENNReal.ofReal C = ENNReal.ofReal C' := by
    by_cases hC_nn : 0 ≤ C
    · simp [C', max_eq_left hC_nn]
    · have hle : C ≤ 0 := le_of_not_ge hC_nn
      simp [C', max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
  rw [hC'_ofReal, ← ENNReal.ofReal_mul hC'_nn] at hR
  have hle : ∫ x, frobNormSq (jac u x - 1) ≤ C' * ∫ x, distSOSq (jac u x) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC'_nn hdist_nn)).mp hR
  exact not_lt_of_ge hle hstrict

end Rigidity
