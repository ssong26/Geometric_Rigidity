import Rigidity.Step
/-! # The optimal laminate, in every dimension `n ≥ 2` -/
open Finset Matrix MeasureTheory

namespace Rigidity
variable {n : ℕ}

theorem frobSq_rows (A : Mat n) : frobSq A = ∑ i, A i ⬝ᵥ A i := by
  simp [frobSq, dotProduct, sq]

theorem exists_normal (F : Mat n) (l : Fin n) :
    ∃ k : Sp n, k ⬝ᵥ k = 1 ∧ ∀ i, i ≠ l → F i ⬝ᵥ k = 0 := by
  have h0 : (F.updateRow l 0).det = 0 := det_eq_zero_of_row_eq_zero l fun j => by simp
  obtain ⟨v, hv, hv2⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hp : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv ?_
    exact dotProduct_self_eq_zero.1 h.symm
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, fun i hi => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · have := congrFun hv2 i
    rw [mulVec, updateRow_ne hi] at this
    rw [dotProduct_smul, this]; simp

/-- A leaf of the laminate is within `(n−1)(s−1)² + (1+δ)²` of `SO(n)`. -/
theorem distSq_leaf {F : Mat n} {l : Fin n} {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hl : F l = δ • Pi.single l 1) (ho : ∀ i j, i ≠ l → j ≠ l → i ≠ j → F i ⬝ᵥ F j = 0)
    (hn : ∀ i, i ≠ l → F i ⬝ᵥ F i = s ^ 2) :
    distSq F ≤ ((n : ℝ) - 1) * (s - 1) ^ 2 + (1 + δ) ^ 2 := by
  obtain ⟨k0, hk0, hk0'⟩ := exists_normal F l
  set Rk : Sp n → Mat n := fun k => Matrix.of fun i => if i = l then k else s⁻¹ • F i with hRk
  have rl : ∀ k, Rk k l = k := fun k => by funext j; simp [hRk]
  have rn : ∀ k i, i ≠ l → Rk k i = s⁻¹ • F i := fun k i hi => by
    funext j; simp [hRk, hi]
  have orth : ∀ k : Sp n, k ⬝ᵥ k = 1 → (∀ i, i ≠ l → F i ⬝ᵥ k = 0) → Rk k * (Rk k)ᵀ = 1 := by
    intro k hk hk'
    ext i j
    have e : (Rk k * (Rk k)ᵀ) i j = Rk k i ⬝ᵥ Rk k j := rfl
    rw [e]
    by_cases hi : i = l
    · by_cases hj : j = l
      · rw [hi, hj, rl, hk, one_apply_eq]
      · rw [hi, rl, rn k j hj, dotProduct_smul, dotProduct_comm, hk' j hj, one_apply_ne (Ne.symm hj)]; simp
    · by_cases hj : j = l
      · rw [hj, rl, rn k i hi, smul_dotProduct, hk' i hi, one_apply_ne hi]; simp
      · rw [rn k i hi, rn k j hj, smul_dotProduct, dotProduct_smul]
        by_cases hij : i = j
        · rw [hij, hn j hj, one_apply_eq]; simp only [smul_eq_mul]; field_simp
        · rw [ho i j hi hj hij, one_apply_ne hij]; simp
  obtain ⟨k, hk, hk', hd⟩ : ∃ k : Sp n, k ⬝ᵥ k = 1 ∧ (∀ i, i ≠ l → F i ⬝ᵥ k = 0) ∧ (Rk k).det = 1 := by
    have h1 : (Rk k0).det * (Rk k0).det = 1 := by
      have := congrArg det (orth k0 hk0 hk0')
      rwa [det_mul, det_transpose, det_one] at this
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact ⟨k0, hk0, hk0', h⟩
    · refine ⟨-k0, by simpa using hk0, fun i hi => by simp [hk0' i hi], ?_⟩
      have : Rk (-k0) = (Rk k0).updateRow l ((-1 : ℝ) • k0) := by
        ext i j
        by_cases hi : i = l
        · subst hi; simp [hRk]
        · simp [hRk, hi, updateRow_ne hi]
      rw [this, det_updateRow_smul]
      have h2 : (Rk k0).updateRow l k0 = Rk k0 := by
        conv_rhs => rw [← updateRow_eq_self (Rk k0) l]
        rw [rl]
      rw [h2, h]; norm_num
  have hR : Rk k ∈ SO n := ⟨mul_eq_one_comm.1 (orth k hk hk'), hd⟩
  refine (ciInf_le (bdd F) ⟨Rk k, hR⟩).trans ?_
  show frobSq (F - Rk k) ≤ _
  rw [frobSq_rows, ← add_sum_erase univ _ (mem_univ l)]
  have h1 : ∀ i ∈ univ.erase l, (F - Rk k) i ⬝ᵥ (F - Rk k) i = (s - 1) ^ 2 := by
    intro i hi
    have hi' := (mem_erase.1 hi).1
    have : (F - Rk k) i = (1 - s⁻¹) • F i := by
      rw [sub_smul, one_smul, ← rn k i hi']; rfl
    rw [this, smul_dotProduct, dotProduct_smul, hn i hi']
    simp only [smul_eq_mul]; field_simp
  rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact l.elim0)), Nat.cast_one]
  have h2 : (F - Rk k) l = δ • Pi.single l 1 - k := by
    rw [← hl]; show F l - Rk k l = _; rw [rl]
  have h3 : |k l| ≤ 1 := by
    have : k l * k l ≤ k ⬝ᵥ k := single_le_sum (f := fun i => k i * k i) (fun i _ => mul_self_nonneg _) (mem_univ l)
    rw [hk] at this
    exact abs_le_one_iff_mul_self_le_one.2 this
  have h4 : (F - Rk k) l ⬝ᵥ (F - Rk k) l ≤ (1 + δ) ^ 2 := by
    rw [h2, sub_dotProduct, dotProduct_sub, dotProduct_sub, hk]
    simp only [smul_dotProduct, dotProduct_smul, single_dotProduct, dotProduct_single, one_mul, mul_one,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    nlinarith [(abs_le.1 h3).1]
  linarith

noncomputable def fκ (κ : ℝ) (F : Mat n) : ℝ := frobSq (F - 1) - κ * distSq F

theorem continuous_fκ (κ : ℝ) : Continuous (fκ κ : Mat n → ℝ) :=
  (continuous_frobSq.comp (continuous_id.sub continuous_const)).sub (continuous_const.mul continuous_distSq)

theorem attains_tree {κ s δ α : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hδ : 0 < δ) (hα : 1 + α ^ 2 = s ^ 2)
    {l : Fin n} (S : Finset (Fin n)) : l ∉ S → ∀ F : Mat n, F l = δ • Pi.single l 1 →
    (∀ i j, i ≠ l → j ≠ l → i ≠ j → F i ⬝ᵥ F j = 0) → (∀ i ∈ S, F i = Pi.single i 1) →
    (∀ i, i ≠ l → i ∉ S → F i ⬝ᵥ F i = s ^ 2) → 0 < F.det →
    Attains (fκ κ) F (((n : ℝ) - 1) * s ^ 2 + n - κ * (((n : ℝ) - 1) * (s - 1) ^ 2 + (1 + δ) ^ 2)
      - 2 * F.trace) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact l.elim0)
  induction S using Finset.induction_on with
  | empty =>
    intro _ F hl ho _ hn hdet
    refine attains_const _ hdet ?_
    have h1 := distSq_leaf hs hδ.le hl ho fun i hi => hn i hi (notMem_empty i)
    have h2 : frobSq F = ((n : ℝ) - 1) * s ^ 2 + δ ^ 2 := by
      rw [frobSq_rows, ← add_sum_erase univ _ (mem_univ l),
        sum_congr rfl fun i hi => hn i (mem_erase.1 hi).1 (notMem_empty i), sum_const,
        card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn1, Nat.cast_one, hl]
      simp only [smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul,
        Pi.single_eq_same, smul_eq_mul]
      ring
    have h3 : frobSq (1 : Mat n) = n := by rw [frobSq_eq_trace]; simp
    unfold fκ
    rw [frobSq_sub, h2, h3, transpose_one, Matrix.one_mul]
    have := mul_le_mul_of_nonneg_left h1 hκ
    nlinarith [sq_nonneg δ]
  | insert j S hj ih =>
    intro hlS F hl ho hS hn hdet
    have hjl : j ≠ l := fun h => hlS (h ▸ mem_insert_self j S)
    have hlS' : l ∉ S := fun h => hlS (mem_insert_of_mem h)
    have hFj : F j = Pi.single j 1 := hS j (mem_insert_self j S)
    obtain ⟨k, hk, hk'⟩ := exists_normal F l
    have hkj : k j = 0 := by simpa [hFj] using hk' j hjl
    have key : ∀ r : ℝ, r ^ 2 = α ^ 2 → 0 < (F + r • vecMulVec (Pi.single j 1) k).det ∧
        Attains (fκ κ) (F + r • vecMulVec (Pi.single j 1) k)
          (((n : ℝ) - 1) * s ^ 2 + n - κ * (((n : ℝ) - 1) * (s - 1) ^ 2 + (1 + δ) ^ 2) - 2 * F.trace) := by
      intro r hr
      set G := F + r • vecMulVec (Pi.single j 1) k with hG
      have gj : G j = F j + r • k := by
        funext i; simp [hG, vecMulVec_apply]
      have gn : ∀ i, i ≠ j → G i = F i := fun i hi => by
        funext i'; simp [hG, vecMulVec_apply, hi]
      have hGu : G = F.updateRow j (F j + r • k) := by
        ext i i'
        by_cases hi : i = j
        · subst hi; rw [updateRow_self, gj]
        · rw [updateRow_ne hi, gn i hi]
      have hz : (F.updateRow j k).det = 0 := by
        refine exists_mulVec_eq_zero_iff.1 ⟨Pi.single j 1, by simp, ?_⟩
        funext i
        rw [mulVec, Pi.zero_apply]
        by_cases hi : i = j
        · subst hi; rw [updateRow_self]; simpa using hkj
        rw [updateRow_ne hi]
        by_cases hil : i = l
        · subst hil; rw [hl]; simp [Ne.symm hi]
        · have := ho i j hil hjl hi
          rwa [hFj] at this
      have hdetG : G.det = F.det := by
        rw [hGu, det_updateRow_add, det_updateRow_smul, hz, updateRow_eq_self]; simp
      have htr : G.trace = F.trace := by
        simp [hG, trace_add, trace_smul, trace_vecMulVec, hkj]
      have hrow : F j ⬝ᵥ k = 0 := hk' j hjl
      refine ⟨hdetG ▸ hdet, ?_⟩
      rw [← htr]
      refine ih hlS' G (by rw [gn l hjl.symm, hl]) ?_ ?_ ?_ (hdetG ▸ hdet)
      · intro i i' hi hi' hii
        by_cases h1 : i = j
        · subst h1
          rw [gj, gn i' (Ne.symm hii), add_dotProduct, ho i i' hi hi' hii, smul_dotProduct,
            dotProduct_comm, hk' i' hi']; simp
        · by_cases h2 : i' = j
          · subst h2
            rw [gj, gn i h1, dotProduct_add, ho i i' hi hi' hii, dotProduct_smul, hk' i hi]; simp
          · rw [gn i h1, gn i' h2, ho i i' hi hi' hii]
      · intro i hi
        have : i ≠ j := fun h => hj (h ▸ hi)
        rw [gn i this, hS i (mem_insert_of_mem hi)]
      · intro i hi hiS
        by_cases h1 : i = j
        · subst h1
          rw [gj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, dotProduct_comm k (F i), hrow, hk, hFj]
          simp only [single_dotProduct, Pi.single_eq_same, smul_eq_mul]
          rw [← hα, ← hr]; ring
        · rw [gn i h1]
          exact hn i hi fun h => (mem_insert.1 h).elim h1 hiS
    obtain ⟨d1, a1⟩ := key α rfl
    obtain ⟨d2, a2⟩ := key (-α) (by ring)
    have e1 : F + (1 - (1/2 : ℝ)) • vecMulVec ((2 * α) • Pi.single j 1) k
        = F + α • vecMulVec (Pi.single j 1) k := by
      rw [smul_vecMulVec, smul_smul]; congr 2; ring
    have e2 : F + (-(1/2 : ℝ)) • vecMulVec ((2 * α) • Pi.single j 1) k
        = F + (-α) • vecMulVec (Pi.single j 1) k := by
      rw [smul_vecMulVec, smul_smul]; congr 2; ring
    have := Attains.step (continuous_fκ κ) (F := F) (a := (2 * α) • Pi.single j 1) (m := k)
      (l := 1/2) (by norm_num) (by norm_num) (by rw [e1]; exact d1) (by rw [e2]; exact d2)
      (by rw [e1]; exact a1) (by rw [e2]; exact a2)
    convert this using 1
    ring

theorem det_one_add_vecMulVec' (a b : Sp n) : (1 + vecMulVec a b).det = 1 + b ⬝ᵥ a := by
  have := det_one_add_replicateCol_mul_replicateRow (ι := Unit) a b
  rwa [show replicateCol Unit a * replicateRow Unit b = vecMulVec a b by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply]] at this

/-- The identity attains a positive value of `|F−I|² − κ dist²` for every `κ < 1+√(n−1)`. -/
theorem attains_one (hn : 2 ≤ n) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1 + √((n : ℝ) - 1)) :
    ∃ σ > 0, Attains (fκ κ) (1 : Mat n) σ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set q := √((n : ℝ) - 1) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hqn : (n : ℝ) - 1 = q ^ 2 := by rw [hq, Real.sq_sqrt (by linarith)]
  set s := 1 + 1 / q with hs
  have hs0 : 0 < s := by positivity
  have hs1 : 1 ≤ s := by rw [hs]; have : 0 < 1 / q := by positivity
                         linarith
  set α := √(s ^ 2 - 1) with hα
  have hα2 : 1 + α ^ 2 = s ^ 2 := by rw [hα, Real.sq_sqrt (by nlinarith)]; ring
  set δ := min (1/2) ((1 + q - κ) / (2 + 3 * κ)) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδ2 : δ * (2 + 3 * κ) ≤ 1 + q - κ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨o, l, hol⟩ : ∃ o l : Fin n, o ≠ l := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  set v : Sp n := α • Pi.single o 1 - (1 - δ) • Pi.single l 1 with hv
  set e : Sp n := Pi.single l 1 with he
  have hvo : v o = α := by simp [hv, he, hol]
  have hvl : v l = -(1 - δ) := by simp [hv, he, hol.symm]
  have hvi : ∀ i, i ≠ o → i ≠ l → v i = 0 := fun i h1 h2 => by simp [hv, he, h1, h2]
  set A : Mat n := 1 + vecMulVec v e with hA
  have ai : ∀ i, A i = Pi.single i 1 + v i • e := fun i => by
    funext j
    simp [hA, vecMulVec_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdetA : A.det = δ := by
    rw [hA, det_one_add_vecMulVec', he, single_dotProduct, hvl]; ring
  have htrA : A.trace = n - 1 + δ := by
    rw [hA, trace_add, trace_one, trace_vecMulVec, he, dotProduct_single, hvl, Fintype.card_fin]; ring
  have hAt := attains_tree hκ0 hs0 hδ hα2 (l := l) (univ.erase o |>.erase l) (by simp) A
    (by rw [ai, hvl, he]; module)
    (by
      intro i j hi hj hij
      rw [ai, ai, he]
      have hz : v i = 0 ∨ v j = 0 := by
        by_cases h1 : i = o
        · exact Or.inr (hvi j (fun h => hij (h1.trans h.symm)) hj)
        · exact Or.inl (hvi i h1 hi)
      rcases hz with h | h <;> simp [h, hi, hj, hij, hi.symm, hj.symm, hij.symm])
    (by
      intro i hi
      have h1 := (mem_erase.1 hi).1
      have h2 := (mem_erase.1 (mem_erase.1 hi).2).1
      rw [ai, hvi i h2 h1]; simp)
    (by
      intro i hi hiS
      have : i = o := by
        by_contra h
        exact hiS (mem_erase.2 ⟨hi, mem_erase.2 ⟨h, mem_univ i⟩⟩)
      subst this
      rw [ai, hvo, he, ← hα2]
      simp [hi, hi.symm]; ring)
    (by rw [hdetA]; exact hδ)
  set σA := ((n : ℝ) - 1) * s ^ 2 + n - κ * (((n : ℝ) - 1) * (s - 1) ^ 2 + (1 + δ) ^ 2) - 2 * A.trace with hσA
  have hσ0 : 0 < σA := by
    have h1 : ((n : ℝ) - 1) * s ^ 2 = (q + 1) ^ 2 := by rw [hqn, hs]; field_simp
    have h2 : ((n : ℝ) - 1) * (s - 1) ^ 2 = 1 := by rw [hqn, hs]; field_simp; ring
    have h3 : (n : ℝ) = q ^ 2 + 1 := by linarith
    rw [hσA, h1, h2, htrA, h3]
    nlinarith [mul_nonneg hκ0 hδ.le, mul_nonneg (mul_nonneg hκ0 hδ.le) (sub_nonneg.2 hδ1)]
  set N := frobSq (vecMulVec v e) with hN
  have hN0 : 0 ≤ N := frobSq_nonneg _
  set t := min (1/2) (σA / (4 * κ * N + 4)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : t * (4 * κ * N + 4) ≤ σA := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have h1t : 0 < 1 - t := by linarith
  have eP : (1 : Mat n) + (1 - t) • vecMulVec ((1 - t)⁻¹ • v) e = A := by
    rw [smul_vecMulVec, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
  have eQ : (1 : Mat n) + (-t) • vecMulVec ((1 - t)⁻¹ • v) e = 1 + vecMulVec ((-t * (1 - t)⁻¹) • v) e := by
    rw [smul_vecMulVec, smul_vecMulVec, smul_smul]
  have dQ : 0 < ((1 : Mat n) + (-t) • vecMulVec ((1 - t)⁻¹ • v) e).det := by
    rw [eQ, det_one_add_vecMulVec', he, single_dotProduct, Pi.smul_apply, hvl, smul_eq_mul]
    have : 0 < (1 - t)⁻¹ := inv_pos.2 h1t
    have h5 : 0 < 1 - δ := by linarith
    have : 0 < t * (1 - t)⁻¹ * (1 - δ) := by positivity
    linarith
  have hB : -(κ * ((t * (1 - t)⁻¹) ^ 2 * N)) ≤ fκ κ ((1 : Mat n) + (-t) • vecMulVec ((1 - t)⁻¹ • v) e) := by
    rw [eQ]; unfold fκ
    have h6 := distSq_le ((1 : Mat n) + vecMulVec ((-t * (1 - t)⁻¹) • v) e)
    have h7 : frobSq ((1 : Mat n) + vecMulVec ((-t * (1 - t)⁻¹) • v) e - 1) = (t * (1 - t)⁻¹) ^ 2 * N := by
      rw [add_sub_cancel_left, hN]; unfold frobSq
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp [vecMulVec_apply]; ring
    have h8 := mul_le_mul_of_nonneg_left h6 hκ0
    have h9 := frobSq_nonneg ((1 : Mat n) + vecMulVec ((-t * (1 - t)⁻¹) • v) e - 1)
    rw [h7] at h8 h9 ⊢; linarith
  have := Attains.step (continuous_fκ κ) (F := (1 : Mat n)) (a := (1 - t)⁻¹ • v) (m := e) (l := t) ht0
    (by linarith) (by rw [eP, hdetA]; exact hδ) dQ (by rw [eP]; exact hAt) (attains_const _ dQ hB)
  refine ⟨_, ?_, this⟩
  have h10 : (1 - t) * (t * (1 - t)⁻¹) ^ 2 ≤ 2 * t ^ 2 := by
    have : (1 - t) * (t * (1 - t)⁻¹) ^ 2 = t ^ 2 / (1 - t) := by field_simp
    rw [this, div_le_iff₀ h1t]; nlinarith [sq_nonneg t]
  have h11 := mul_le_mul_of_nonneg_right h10 (mul_nonneg hκ0 hN0)
  have h12 := mul_le_mul_of_nonneg_left ht2 ht0.le
  have h13 : 0 < t * σA := mul_pos ht0 hσ0
  have h14 : 0 < t ^ 2 := by positivity
  nlinarith

end Rigidity
