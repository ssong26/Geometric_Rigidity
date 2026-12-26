import Rigidity.VolumeStep
import Rigidity.IncValue
import Rigidity.IncompressibleLower
/-! # The sharp constant for volume-preserving deformations -/
open Finset Matrix MeasureTheory

namespace Rigidity
variable {n : ℕ}

/-- An orthonormal frame. -/
def Orth (t : Fin n → Sp n) : Prop := ∀ i j, t i ⬝ᵥ t j = if i = j then 1 else 0

/-- `F` has determinant one and singular values `v`. -/
def HasStretch (F : Mat n) (v : Fin n → ℝ) : Prop :=
  F.det = 1 ∧ ∃ t, Orth t ∧ Fᵀ * F = ∑ k, v k ^ 2 • vecMulVec (t k) (t k)

/-- The function whose integral is estimated. -/
noncomputable def gκ (κ : ℝ) (F : Mat n) : ℝ := frobSq F - n - κ * distSq F

theorem frame_mul (t : Fin n → Sp n) (a : Fin n → ℝ) :
    ∑ k, a k • vecMulVec (t k) (t k) = (Matrix.of t)ᵀ * Matrix.diagonal a * Matrix.of t := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  simp [Matrix.mul_diagonal, vecMulVec_apply]; ring

theorem gκ_ge {κ : ℝ} (hκ : 0 ≤ κ) {F : Mat n} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hp : ∏ i, v i = 1)
    (h : HasStretch F v) : ∑ i, v i ^ 2 - n - κ * ∑ i, (v i - 1) ^ 2 ≤ gκ κ F := by
  obtain ⟨hd, t, ht, hF⟩ := h
  rw [frame_mul t fun k => v k ^ 2] at hF
  set T : Mat n := Matrix.of t with hT
  have h1 : T * Tᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]; exact ht i j
  have h2 : Tᵀ * T = 1 := mul_eq_one_comm.1 h1
  have f1 : frobSq F = ∑ i, v i ^ 2 := by
    rw [frobSq_eq_trace, hF, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.trace_diagonal]
  set S : Mat n := Tᵀ * Matrix.diagonal (fun i => (v i)⁻¹) * T with hS
  have hSt : Sᵀ = S := by
    rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have m3 : ∀ a b : Fin n → ℝ, Tᵀ * Matrix.diagonal a * T * (Tᵀ * Matrix.diagonal b * T)
      = Tᵀ * Matrix.diagonal (fun i => a i * b i) * T := fun a b => by
    calc _ = Tᵀ * Matrix.diagonal a * (T * Tᵀ) * Matrix.diagonal b * T := by simp only [Matrix.mul_assoc]
      _ = Tᵀ * (Matrix.diagonal a * Matrix.diagonal b) * T := by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  have r1 : (F * S)ᵀ * F = Tᵀ * Matrix.diagonal v * T := by
    rw [Matrix.transpose_mul, hSt, Matrix.mul_assoc, hF, hS, m3]
    congr 3; funext i; have := (hv i).ne'; field_simp
  have r2 : (F * S)ᵀ * (F * S) = 1 := by
    rw [← Matrix.mul_assoc, r1, hS, m3]
    have : (fun i => v i * (v i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hv i).ne'
    rw [this, Matrix.diagonal_one, Matrix.mul_one, h2]
  have r3 : (F * S).det = 1 := by
    have e : T.det * T.det = 1 := by
      have := congrArg Matrix.det h1
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [Matrix.det_mul, hd, hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      prod_inv_distrib, hp]
    linarith
  have h3 : distSq F ≤ frobSq (F - F * S) := ciInf_le (bdd F) ⟨F * S, r2, r3⟩
  rw [frobSq_sub_rot ⟨r2, r3⟩, r1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    Matrix.trace_diagonal, f1] at h3
  have h4 : distSq F ≤ ∑ i, (v i - 1) ^ 2 := by rw [sum_sub_one_sq]; exact h3
  rw [gκ, f1]
  linarith [mul_le_mul_of_nonneg_left h4 hκ]

/-- The rotation that diagonalises the `2 × 2` block. -/
theorem block {a d β : ℝ} (ha : 1 < a) (hd : d < 1) (hβ : β ^ 2 = (a - 1) * (1 - d)) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ a * c ^ 2 + d * s ^ 2 = 1 ∧ a * s ^ 2 + d * c ^ 2 = a * d + β ^ 2 ∧
      (a - d) * (c * s) = β := by
  have h1 : 0 < a - d := by linarith
  have h2 : 0 < (1 - d) / (a - d) := div_pos (by linarith) h1
  have hc : √((1 - d) / (a - d)) ^ 2 = (1 - d) / (a - d) := Real.sq_sqrt h2.le
  have hc0 : 0 < √((1 - d) / (a - d)) := Real.sqrt_pos.2 h2
  set c := √((1 - d) / (a - d))
  have hc' : (a - d) * c ^ 2 = 1 - d := by rw [hc]; field_simp
  have e : (a - d) * (c * (β / ((a - d) * c))) = β := by field_simp
  have hs : (β / ((a - d) * c)) ^ 2 = 1 - c ^ 2 := by
    rw [div_pow, hβ, div_eq_iff (by positivity)]
    linear_combination (-(a - d) * (1 - c ^ 2) + (a - 1)) * hc' - (a - 1) * hc' + (1 - d) * hc'
  refine ⟨c, β / ((a - d) * c), by rw [hs]; ring, ?_, ?_, e⟩
  · rw [hs]; linear_combination hc'
  · rw [hs, hβ]; linear_combination -hc'

theorem sum_two {M : Type*} [AddCommMonoid M] {i j : Fin n} (hij : j ≠ i) (f : Fin n → M) :
    ∑ k, f k = f i + (f j + ∑ k ∈ (univ.erase i).erase j, f k) := by
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hij, mem_univ j⟩)]

/-- **The splitting on the level of matrices.** -/
theorem HasStretch.split {F : Mat n} {v v' : Fin n → ℝ} {i j : Fin n} (hij : j ≠ i)
    (hi : v' i = 1) (hj : v' j = v i * v j) (hr : ∀ k, k ≠ i → k ≠ j → v' k = v k)
    (h1 : 1 < v i) (h2 : v j < 1) (h0 : 0 < v j) {t : Fin n → Sp n} (hd : F.det = 1) (ht : Orth t)
    (hF : Fᵀ * F = ∑ k, v' k ^ 2 • vecMulVec (t k) (t k)) {β : ℝ}
    (hβ : β ^ 2 = (v i ^ 2 - 1) * (1 - v j ^ 2)) :
    HasStretch (F * (1 + vecMulVec (t i) (β • t j))) v := by
  obtain ⟨c, s, e1, e2, e3, e4⟩ := block (a := v i ^ 2) (d := v j ^ 2) (by nlinarith) (by nlinarith) hβ
  set x := t i with hx
  set y := t j with hy
  have xx : x ⬝ᵥ x = 1 := by simpa using ht i i
  have yy : y ⬝ᵥ y = 1 := by simpa using ht j j
  have xy : x ⬝ᵥ y = 0 := by simpa [hij.symm] using ht i j
  have yx : y ⬝ᵥ x = 0 := by simpa [hij] using ht j i
  refine ⟨by rw [Matrix.det_mul, hd, det_shear, smul_dotProduct, yx, smul_zero, add_zero, one_mul], ?_⟩
  set t' : Fin n → Sp n := fun k => if k = i then c • x + s • y else if k = j then (-s) • x + c • y else t k with ht'
  have ti : t' i = c • x + s • y := by simp [ht']
  have tj : t' j = (-s) • x + c • y := by simp [ht', hij]
  have tk : ∀ k, k ≠ i → k ≠ j → t' k = t k := fun k h h' => by simp [ht', h, h']
  refine ⟨t', ?_, ?_⟩
  · intro k l
    have kx : ∀ k, k ≠ i → t k ⬝ᵥ x = 0 := fun k h => by simpa [h] using ht k i
    have ky : ∀ k, k ≠ j → t k ⬝ᵥ y = 0 := fun k h => by simpa [h] using ht k j
    have xk : ∀ k, k ≠ i → x ⬝ᵥ t k = 0 := fun k h => by simpa [h.symm] using ht i k
    have yk : ∀ k, k ≠ j → y ⬝ᵥ t k = 0 := fun k h => by simpa [h.symm] using ht j k
    by_cases ki : k = i
    · by_cases li : l = i
      · rw [ki, li, ti]; simp [xx, yy, xy, yx]; linarith
      by_cases lj : l = j
      · rw [ki, lj, ti, tj]; simp [xx, yy, xy, yx, hij.symm]; ring
      · rw [ki, ti, tk l li lj]; simp [xk l li, yk l lj, Ne.symm li]
    by_cases kj : k = j
    · by_cases li : l = i
      · rw [kj, li, ti, tj]; simp [xx, yy, xy, yx, hij]; ring
      by_cases lj : l = j
      · rw [kj, lj, tj]; simp [xx, yy, xy, yx]; linarith
      · rw [kj, tj, tk l li lj]; simp [xk l li, yk l lj, Ne.symm lj]
    · by_cases li : l = i
      · rw [li, ti, tk k ki kj]; simp [kx k ki, ky k kj, ki]
      by_cases lj : l = j
      · rw [lj, tj, tk k ki kj]; simp [kx k ki, ky k kj, kj]
      · rw [tk k ki kj, tk l li lj]; exact ht k l
  · -- `FᵀF x = x`
    have hsum : ∑ k, v k ^ 2 • vecMulVec (t' k) (t' k) = v i ^ 2 • vecMulVec (t' i) (t' i) +
        (v j ^ 2 • vecMulVec (t' j) (t' j) + ∑ k ∈ (univ.erase i).erase j, v' k ^ 2 • vecMulVec (t k) (t k)) := by
      rw [sum_two hij]
      congr 2
      refine sum_congr rfl fun k hk => ?_
      have k1 := (mem_erase.1 hk).1
      have k2 := (mem_erase.1 (mem_erase.1 hk).2).1
      rw [tk k k2 k1, hr k k2 k1]
    have hM := hF
    rw [sum_two hij, hi, hj] at hM
    set M := Fᵀ * F with hMd
    set Rm := ∑ k ∈ (univ.erase i).erase j, v' k ^ 2 • vecMulVec (t k) (t k)
    have Mx : M *ᵥ x = x := by
      rw [hF, Matrix.sum_mulVec, sum_eq_single i]
      · rw [hi, one_pow, one_smul, vecMulVec_mulVec, xx]; simp [hx]
      · intro k _ hk
        have : t k ⬝ᵥ x = 0 := by simpa [hk] using ht k i
        rw [Matrix.smul_mulVec, vecMulVec_mulVec, this]; simp
      · simp
    have hMt : Mᵀ = M := by rw [hMd, Matrix.transpose_mul, Matrix.transpose_transpose]
    have xM : x ᵥ* M = x := by rw [← hMt, Matrix.vecMul_transpose, Mx]
    have e5 : (F * (1 + vecMulVec x (β • y)))ᵀ * (F * (1 + vecMulVec x (β • y)))
        = M + vecMulVec x (β • y) + vecMulVec (β • y) x + β ^ 2 • vecMulVec y y := by
      have a1 : (1 + vecMulVec x (β • y))ᵀ = 1 + vecMulVec (β • y) x := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec]
      have a2 : M * vecMulVec x (β • y) = vecMulVec x (β • y) := by rw [Matrix.mul_vecMulVec, Mx]
      have a3 : vecMulVec (β • y) x * M = vecMulVec (β • y) x := by rw [Matrix.vecMulVec_mul, xM]
      have a4 : vecMulVec (β • y) x * vecMulVec x (β • y) = β ^ 2 • vecMulVec y y := by
        rw [Matrix.vecMulVec_mul_vecMulVec, xx]; ext a b; simp [vecMulVec_apply]; ring
      rw [Matrix.transpose_mul, a1]
      calc _ = (1 + vecMulVec (β • y) x) * M * (1 + vecMulVec x (β • y)) := by
            rw [hMd]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.add_mul, Matrix.one_mul, a3, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, a2, a4]; abel
    rw [e5, hsum, hM, ti, tj]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(x a * x b)) * e2 - (y a * y b) * e3 - (x a * y b + y a * x b) * e4

/-- **The laminate**: if every matrix with singular values `v` reaches `s`, so does the identity. -/
theorem VReach.tree {f : Mat n → ℝ} (hf : Continuous f) {s : ℝ} (N : ℕ) : ∀ v : Fin n → ℝ,
    (univ.filter fun i => v i ≠ 1).card ≤ N → (∀ i, 0 < v i) → ∏ i, v i = 1 →
    (∀ F, HasStretch F v → VReach f F s) → VReach f 1 s := by
  have base : ∀ v : Fin n → ℝ, (∀ i, v i = 1) → HasStretch (1 : Mat n) v := fun v h =>
    ⟨Matrix.det_one, fun i => Pi.single i 1, fun i j => by simp [Pi.single_apply, eq_comm], by
      ext a b
      simp [h, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]⟩
  induction N with
  | zero =>
    intro v hN _ _ h
    refine h 1 (base v fun i => ?_)
    by_contra hi
    have := card_pos.2 ⟨i, show i ∈ univ.filter fun i => v i ≠ 1 by simpa using hi⟩
    omega
  | succ N ih =>
    intro v hN hv hp h
    by_cases hall : ∀ i, v i = 1
    · exact h 1 (base v hall)
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    obtain ⟨i, hi⟩ : ∃ i, 1 < v i := by
      by_contra hc; push Not at hc
      have := prod_lt_prod₀ (s := univ) (fun i _ => hv i) (fun i _ => hc i) ⟨i0, mem_univ _, lt_of_le_of_ne (hc i0) hi0⟩
      rw [hp, prod_const_one] at this; exact lt_irrefl _ this
    obtain ⟨j, hj⟩ : ∃ j, v j < 1 := by
      by_contra hc; push Not at hc
      have := prod_lt_prod₀ (s := univ) (f := fun _ : Fin n => (1:ℝ)) (fun i _ => one_pos) (fun i _ => hc i)
        ⟨i0, mem_univ _, lt_of_le_of_ne (hc i0) (Ne.symm hi0)⟩
      rw [hp, prod_const_one] at this; exact lt_irrefl _ this
    have hij : j ≠ i := fun e => by rw [e] at hj; linarith
    set v' : Fin n → ℝ := fun k => if k = i then 1 else if k = j then v i * v j else v k with hv'
    have vi : v' i = 1 := by simp [hv']
    have vj : v' j = v i * v j := by simp [hv', hij]
    have vk : ∀ k, k ≠ i → k ≠ j → v' k = v k := fun k h h' => by simp [hv', h, h']
    have hjm : j ∈ univ.erase i := mem_erase.2 ⟨hij, mem_univ j⟩
    refine ih v' ?_ ?_ ?_ ?_
    · have : (univ.filter fun k => v' k ≠ 1) ⊆ (univ.filter fun k => v k ≠ 1).erase i := by
        intro k hk
        have hk1 := (mem_filter.1 hk).2
        have k1 : k ≠ i := fun e => hk1 (by rw [e, vi])
        refine mem_erase.2 ⟨k1, mem_filter.2 ⟨mem_univ k, ?_⟩⟩
        by_cases k2 : k = j
        · rw [k2]; exact hj.ne
        · rwa [← vk k k1 k2]
      have h3 := card_le_card this
      rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ i, hi.ne'⟩)] at h3
      omega
    · intro k
      by_cases k1 : k = i
      · rw [k1, vi]; exact one_pos
      by_cases k2 : k = j
      · rw [k2, vj]; exact mul_pos (hv i) (hv j)
      · rw [vk k k1 k2]; exact hv k
    · rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ hjm] at hp ⊢
      rw [vi, vj, prod_congr rfl fun k hk => vk k (mem_erase.1 (mem_erase.1 hk).2).1 (mem_erase.1 hk).1]
      linarith
    · rintro F ⟨hd, t, ht, hF⟩
      have hsq : 0 ≤ (v i ^ 2 - 1) * (1 - v j ^ 2) := by
        have := hv j
        exact mul_nonneg (by nlinarith) (by nlinarith)
      set β := √((v i ^ 2 - 1) * (1 - v j ^ 2)) with hβ
      have hβ2 : β ^ 2 = (v i ^ 2 - 1) * (1 - v j ^ 2) := Real.sq_sqrt hsq
      refine VReach.step hf (m := t j) (w := t i) (b := 2 * β) ?_ ?_ ?_ ?_
      · simpa [hij] using ht j i
      · simpa using ht j j
      · exact h _ (HasStretch.split hij vi vj vk hi hj (hv j) hd ht hF (by rw [← hβ2]; ring))
      · exact h _ (HasStretch.split hij vi vj vk hi hj (hv j) hd ht hF (by rw [← hβ2]; ring))

theorem continuous_gκ (κ : ℝ) : Continuous (gκ κ : Mat n → ℝ) :=
  (continuous_frobSq.sub continuous_const).sub (continuous_const.mul continuous_distSq)

/-- **The constant `M_n` is sharp for volume-preserving deformations**, `n ≥ 2`: for every `κ < M_n`
there is a smooth volume-preserving diffeomorphism, equal to the identity outside a compact subset
of `Ω`, that violates the inequality with the constant `κ`. -/
theorem incompressible_sharp (hn : 2 ≤ n) {κ : ℝ} (hκ : κ < incConst n) {Ω : Set (Sp n)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u v : Sp n → Sp n, ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      Function.LeftInverse v u ∧ Function.RightInverse v u ∧
      HasCompactSupport (fun x => u x - x) ∧ tsupport (fun x => u x - x) ⊆ Ω ∧
      (∀ x, (grad u x).det = 1) ∧
      κ * ∫ x in Ω, distSq (grad u x) < ∫ x in Ω, frobSq (grad u x - 1) := by
  rcases lt_or_ge κ 0 with hκ0 | hκ0
  · exact incompressible_at_least_two hn (by linarith) hΩ hne
  obtain ⟨r, ⟨v, hv, hp, hne1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (incSet_nonempty hn) hκ
  rw [lt_div_iff₀ (sum_sub_one_pos hne1)] at hr
  set γ := ∑ i, v i ^ 2 - n - κ * ∑ i, (v i - 1) ^ 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have reach : VReach (gκ κ) (1 : Mat n) γ := VReach.tree (continuous_gκ κ) _ v le_rfl hv hp fun F hF =>
    VReach.const _ (gκ_ge hκ0 hv hp hF)
  obtain ⟨c, hc⟩ := hne
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ c hc
  set U := Metric.ball c ρ
  have hV : 0 < volume.real U := ENNReal.toReal_pos (Metric.measure_ball_pos volume c hρ).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨u, hu, hI⟩ := reach U Metric.isOpen_ball Metric.isBounded_ball (γ * volume.real U / 2) (by positivity)
  simp only [Matrix.one_mul] at hI
  obtain ⟨w, sw, l1, l2⟩ := diffeo hu.1 hu.2.1 fun x => by rw [hu.2.2.2]; norm_num
  have su1 : ContDiff ℝ 1 u := hu.1.of_le (by exact_mod_cast le_top)
  have hF : Fixed Ω u := ⟨su1, hu.2.1, hu.2.2.1.trans hρΩ⟩
  have hFU : Fixed U u := ⟨su1, hu.2.1, hu.2.2.1⟩
  refine ⟨u, w, hu.1, sw, l1, l2, hF.compact, hF.inside, hu.2.2.2, ?_⟩
  have a := hF.admissible
  have e : ∀ x, gκ κ (grad u x) = frobSq (grad u x - 1) + 2 * (grad u x - 1).trace - κ * distSq (grad u x) := fun x => by
    rw [gκ, frobSq_sub_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]; ring
  have h1 : ∫ x in U, gκ κ (grad u x) = ∫ x, gκ κ (grad u x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [e, hFU.out hx, distSq_one]; simp [frobSq]
  have h2 : ∫ x, gκ κ (grad u x) = (∫ x, frobSq (grad u x - 1)) - κ * ∫ x, distSq (grad u x) := by
    simp_rw [e]
    have e1 := integral_sub (a.sq.add (a.tr.const_mul 2)) ((integrable_dist su1 hF.compact).const_mul κ)
    have e2 := integral_add a.sq (a.tr.const_mul 2)
    simp only [Pi.add_apply] at e1
    rw [e1, e2, integral_const_mul, integral_const_mul, a.tr0]; ring
  have h3 : ∫ x in Ω, distSq (grad u x) = ∫ x, distSq (grad u x) := by
    rw [hF.int_dist]; simp only [add_sub_cancel]
  rw [h3, hF.int_frob]
  rw [h1, h2] at hI
  have : 0 < γ * volume.real U := by positivity
  linarith

end Rigidity
