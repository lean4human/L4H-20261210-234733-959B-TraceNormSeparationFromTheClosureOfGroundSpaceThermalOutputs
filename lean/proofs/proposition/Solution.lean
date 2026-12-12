import Target

open Matrix ComplexConjugate
open scoped Matrix.Norms.Frobenius

variable {G N : Type} [Fintype G] [Fintype N]

lemma wp_norm_sq (A : Matrix N G ℂ) :
    ‖A‖ ^ 2 = (trace (A * Aᴴ)).re := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, trace, diag_apply, Matrix.mul_apply, Complex.re_sum,
    conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma wp_norm_sq' (A : Matrix N G ℂ) :
    ‖A‖ ^ 2 = (trace (Aᴴ * A)).re := by
  rw [wp_norm_sq, trace_mul_comm]

lemma wp_row_le [DecidableEq N] (A : Matrix N G ℂ) {f : G → N} (hf : Function.Injective f) :
    ‖A.submatrix f id‖ ≤ ‖A‖ := by
  rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  let b := fun i => ∑ j, ‖A i j‖ ^ (2 : ℝ)
  change ∑ i, b (f i) ≤ ∑ i, b i
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro i _ _
    unfold b
    positivity)

variable [DecidableEq G]

lemma wp_isom (W : Matrix N G ℂ) (h : Wᴴ * W = 1) (B : Matrix G G ℂ) :
    ‖W * B‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wp_norm_sq', wp_norm_sq' B, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul]

lemma wp_contract [DecidableEq N] (U : Matrix N N ℂ) (hu : Uᴴ * U = 1)
    {f : G → N} (hf : Function.Injective f) (B : Matrix G G ℂ) :
    ‖U.submatrix f f * B‖ ≤ ‖B‖ := by
  let W := U.submatrix id f
  have hw : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hu,
      submatrix_one f hf]
  have h := wp_row_le (W * B) hf
  rw [wp_isom _ hw, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at h
  exact h

def wpShort (A : Matrix G G ℂ) : Prop :=
  (∀ X : Matrix G G ℂ, ‖A * X‖ ≤ ‖X‖) ∧ (∀ X : Matrix G G ℂ, ‖Aᴴ * X‖ ≤ ‖X‖)

lemma wpShort.adjoint {A : Matrix G G ℂ} (h : wpShort A) : wpShort Aᴴ :=
  ⟨h.2, by rw [conjTranspose_conjTranspose]; exact h.1⟩

lemma wpShort.right {A : Matrix G G ℂ} (h : wpShort A) (X : Matrix G G ℂ) :
    ‖X * A‖ ≤ ‖X‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul]
  exact (h.2 Xᴴ).trans_eq (frobenius_norm_conjTranspose X)

lemma wpShort.bound {A : Matrix G G ℂ} (h : wpShort A) :
    ‖A‖ ≤ ‖(1 : Matrix G G ℂ)‖ := by
  simpa using h.1 1

lemma wpShort.phase {A : Matrix G G ℂ} (h : wpShort A) : wpShort (Complex.I • A) := by
  constructor
  · intro X
    simpa [Matrix.smul_mul, norm_smul] using h.1 X
  · intro X
    simpa [conjTranspose_smul, Matrix.smul_mul, norm_smul] using h.2 X

noncomputable def wpR (A B : Matrix G G ℂ) : ℝ := (trace (A * Bᴴ)).re

omit [DecidableEq G] in
lemma wp_symm (A B : Matrix G G ℂ) : wpR A B = wpR B A := by
  have e := trace_conjTranspose (A * Bᴴ)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at e
  simp [wpR, e]

lemma wp_sub_sq (A B : Matrix G G ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * wpR A B := by
  rw [wp_norm_sq, wp_norm_sq, wp_norm_sq, conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub]
  simp only [trace_sub, Complex.sub_re]
  have h := wp_symm B A
  unfold wpR at *
  linarith

lemma wp_one_sq : ‖(1 : Matrix G G ℂ)‖ ^ 2 = (Fintype.card G : ℝ) := by
  rw [wp_norm_sq]
  simp

lemma wp_defect {A : Matrix G G ℂ} (h : wpShort A) :
    ‖A * Aᴴ - 1‖ ^ 2 ≤ ‖(1 : Matrix G G ℂ)‖ ^ 2 - ‖A‖ ^ 2 := by
  have h1 : ‖A * Aᴴ‖ ≤ ‖A‖ := (h.1 _).trans_eq (frobenius_norm_conjTranspose A)
  have h2 : wpR (A * Aᴴ) 1 = ‖A‖ ^ 2 := by simp [wpR, wp_norm_sq A]
  rw [wp_sub_sq, h2]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

lemma wp_sum_sq (A B : Matrix G G ℂ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * wpR A B := by
  rw [wp_norm_sq, wp_norm_sq, wp_norm_sq, conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, Complex.add_re]
  have h := wp_symm B A
  unfold wpR at *
  linarith

lemma wp_scale (A B : Matrix G G ℂ) (a b : ℝ) :
    wpR (a • A) (b • B) = a * b * wpR A B := by
  simp [wpR, conjTranspose_smul, trace_smul, Complex.real_smul]
  ring

lemma wp_residual (A B C : Matrix G G ℂ) :
    ‖(3 : ℝ) • A + (4 : ℝ) • B - (5 : ℝ) • C‖ ^ 2 =
    9 * ‖A‖ ^ 2 + 16 * ‖B‖ ^ 2 + 25 * ‖C‖ ^ 2 +
      24 * wpR A B - 30 * wpR A C - 40 * wpR B C := by
  have add (X Y Z : Matrix G G ℂ) : wpR (X + Y) Z = wpR X Z + wpR Y Z := by
    simp [wpR, Matrix.add_mul]
  rw [wp_sub_sq, wp_sum_sq, add, wp_scale, wp_scale, wp_scale]
  norm_num [norm_smul]
  ring

-- Each missing squared norm appears with a positive coefficient in the error budget.
lemma wp_small {r a b c x y z t : ℝ}
    (hr : 0 ≤ r) (ha : a ≤ r^2) (hb : b ≤ r^2) (hc : c ≤ r^2)
    (hx : x ≤ 1 / 1000000 * r^2)
    (hy : (3 / 5 - 1 / 1000000) * r^2 ≤ y)
    (hz : (4 / 5 - 1 / 1000000) * r^2 ≤ z)
    (ht : t ^ 2 = 9 * a + 16 * b + 25 * c + 24 * x - 30 * y - 40 * z) :
    t ≤ r / 100 ∧ r ^ 2 - a ≤ (r / 100) ^ 2 ∧ r ^ 2 - b ≤ (r / 100) ^ 2 ∧
      r ^ 2 - c ≤ (r / 100) ^ 2 := by
  have h : t^2 + 9 * (r^2 - a) + 16 * (r^2 - b) + 25 * (r^2 - c) ≤ (r / 100)^2 := by
    linarith [sq_nonneg r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith
  all_goals linarith [sq_nonneg t]

lemma wp_expand (A B C : Matrix G G ℂ) :
    let S := (3 : ℝ) • A + (4 : ℝ) • B
    let T := (5 : ℝ) • C
    (12 : ℝ) • (A * Bᴴ + B * Aᴴ) =
      (S * Sᴴ - T * Tᴴ) + (25 : ℝ) • (C * Cᴴ - 1) -
        (9 : ℝ) • (A * Aᴴ - 1) - (16 : ℝ) • (B * Bᴴ - 1) := by
  dsimp only
  simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma wp_diff (S T : Matrix G G ℂ) (r : ℝ)
    (hs : ∀ X : Matrix G G ℂ, ‖S * X‖ ≤ 7 * ‖X‖)
    (ht : ∀ X : Matrix G G ℂ, ‖T * X‖ ≤ 5 * ‖X‖)
    (hd : ‖S - T‖ ≤ r / 100) :
    ‖S * Sᴴ - T * Tᴴ‖ ≤ 12 * (r / 100) := by
  have e : S * Sᴴ - T * Tᴴ = S * (S - T)ᴴ + (T * (S - T)ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [frobenius_norm_conjTranspose (T * _)]
  have h := add_le_add (hs (S - T)ᴴ) (ht (S - T)ᴴ)
  rw [frobenius_norm_conjTranspose] at h
  linarith

lemma wp_mixed_bound {A B C : Matrix G G ℂ}
    (ha : wpShort A) (hb : wpShort B) (hc : wpShort C)
    {r : ℝ} (hr : 0 ≤ r)
    (hd : ‖(3 : ℝ) • A + (4 : ℝ) • B - (5 : ℝ) • C‖ ≤ r / 100)
    (da : ‖A * Aᴴ - 1‖ ≤ r / 100) (db : ‖B * Bᴴ - 1‖ ≤ r / 100)
    (dc : ‖C * Cᴴ - 1‖ ≤ r / 100) :
    ‖A * Bᴴ + B * Aᴴ‖ ≤ r / 10 := by
  have h := wp_diff ((3 : ℝ) • A + (4 : ℝ) • B) ((5 : ℝ) • C) r (by
    intro X
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    apply (norm_add_le _ _).trans
    norm_num [norm_smul]
    linarith [ha.1 X, hb.1 X]) (by
    intro X
    rw [Matrix.smul_mul]
    norm_num [norm_smul]
    linarith [hc.1 X]) hd
  have e := congrArg (fun X : Matrix G G ℂ => ‖X‖) (wp_expand A B C)
  have q := le_of_eq e
  have b := q.trans (norm_sub_le _ _)
  have b' := b.trans (add_le_add (norm_sub_le _ _) (le_refl _))
  have b'' := b'.trans (add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _))
  simp only [norm_smul, Real.norm_eq_abs, show |(12 : ℝ)| = 12 by norm_num,
    show |(25 : ℝ)| = 25 by norm_num, show |(9 : ℝ)| = 9 by norm_num,
    show |(16 : ℝ)| = 16 by norm_num] at b''
  linarith only [b'', h, da, db, dc, hr]

lemma wp_three {A B C : Matrix G G ℂ} (ha : wpShort A) (hb : wpShort B) (hc : wpShort C)
    (hx : wpR A B ≤ 1 / 1000000 * (Fintype.card G : ℝ))
    (hy : (3 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR A C)
    (hz : (4 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR B C) :
    let r := ‖(1 : Matrix G G ℂ)‖
    ‖A * Bᴴ + B * Aᴴ‖ ≤ r / 10 ∧ ‖Aᴴ * A - 1‖ ≤ r / 100 ∧ ‖B * Bᴴ - 1‖ ≤ r / 100 := by
  rw [← wp_one_sq] at hx hy hz
  obtain ⟨hd, ea, eb, ec⟩ := wp_small (norm_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) ha.bound 2)
    (pow_le_pow_left₀ (norm_nonneg _) hb.bound 2)
    (pow_le_pow_left₀ (norm_nonneg _) hc.bound 2) hx hy hz (wp_residual A B C)
  have h := wp_defect ha.adjoint
  rw [conjTranspose_conjTranspose, frobenius_norm_conjTranspose A] at h
  refine ⟨wp_mixed_bound ha hb hc (norm_nonneg _) hd ?_ ?_ ?_, ?_, ?_⟩
  · exact le_of_sq_le_sq ((wp_defect ha).trans ea) (by positivity)
  · exact le_of_sq_le_sq ((wp_defect hb).trans eb) (by positivity)
  · exact le_of_sq_le_sq ((wp_defect hc).trans ec) (by positivity)
  · exact le_of_sq_le_sq (h.trans ea) (by positivity)
  · exact le_of_sq_le_sq ((wp_defect hb).trans eb) (by positivity)

lemma wp_lower {A B : Matrix G G ℂ} (ha : wpShort A) (hb : wpShort B) :
    ‖(1 : Matrix G G ℂ)‖ ≤ ‖B * Bᴴ - 1‖ + ‖Aᴴ * A - 1‖ + ‖A * Bᴴ‖ := by
  have h : ‖Bᴴ‖ ≤ ‖Aᴴ * A - 1‖ + ‖A * Bᴴ‖ := by
    have e : Bᴴ = Aᴴ * (A * Bᴴ) - (Aᴴ * A - 1) * Bᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]
      abel
    calc
      _ = ‖Aᴴ * (A * Bᴴ) - (Aᴴ * A - 1) * Bᴴ‖ := congrArg norm e
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (ha.2 _) (hb.adjoint.right _)).trans_eq
        (add_comm _ _))
  have t := norm_sub_le (B * Bᴴ) (B * Bᴴ - 1)
  rw [sub_sub_cancel] at t
  linarith [hb.1 Bᴴ]

lemma wp_separate {A B : Matrix G G ℂ} {r : ℝ}
    (h : ‖A * Bᴴ + B * Aᴴ‖ ≤ r / 10)
    (k : ‖A * (Complex.I • B)ᴴ + (Complex.I • B) * Aᴴ‖ ≤ r / 10) :
    ‖A * Bᴴ‖ ≤ r / 10 := by
  have e : A * (Complex.I • B)ᴴ + (Complex.I • B) * Aᴴ =
      (-Complex.I) • (A * Bᴴ - B * Aᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul] at k
  have p := (norm_add_le _ _).trans (add_le_add h k)
  rw [show A * Bᴴ + B * Aᴴ + (A * Bᴴ - B * Aᴴ) = (2 : ℝ) • (A * Bᴴ) by
    rw [two_smul]; abel, norm_smul] at p
  norm_num at p
  linarith

lemma wp_impossible [Nonempty G] (A B C D : Matrix G G ℂ)
    (ha : wpShort A) (hb : wpShort B) (hc : wpShort C) (hd : wpShort D)
    (hab : wpR A B ≤ 1 / 1000000 * (Fintype.card G : ℝ))
    (hai : wpR A (Complex.I • B) ≤ 1 / 1000000 * (Fintype.card G : ℝ))
    (hac : (3 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR A C)
    (had : (3 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR A D)
    (hbc : (4 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR B C)
    (hbd : (4 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR (Complex.I • B) D) :
    False := by
  obtain ⟨hs, ea, eb⟩ := wp_three ha hb hc hab hac hbc
  have hk := (wp_three ha hb.phase hd hai had hbd).1
  have hp : 0 < ‖(1 : Matrix G G ℂ)‖ := norm_pos_iff.mpr one_ne_zero
  linarith [wp_separate hs hk, wp_lower ha hb]

variable {m : ℕ}

def wpE : Fin 4 → ℕ := ![0, 1, 3, 7]

-- Equal nonzero gaps determine both levels, even when the bath has degeneracies.
lemma wp_gaps : ∀ j k l p : Fin 4, j ≠ k →
    wpE l + wpE k = wpE p + wpE j → l = j ∧ p = k := by
  decide

lemma wp_energy (j : Fin 4) : (![0, 1, 3, 7] : Fin 4 → ℝ) j = (wpE j : ℝ) := by
  fin_cases j <;> norm_num [wpE]

lemma wp_diag (E : Fin 4 → ℝ) (e : Fin m → ℝ) :
    ngTotalH E e = diagonal (fun z : Fin 4 × Fin m => ((E z.1 + e z.2 : ℝ) : ℂ)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [ngTotalH, kroneckerMap_apply, hi, ha]

variable {e : Fin m → ℝ} {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}

lemma wp_support (hu : ngEnergyConserving ![0, 1, 3, 7] e U)
    {j l : Fin 4} {a b : Fin m} (hne : U (j,b) (l,a) ≠ 0) :
    (wpE l : ℝ) + e a = wpE j + e b := by
  have h := hu.2
  rw [wp_diag] at h
  have t := congrFun (congrFun h (j,b)) (l,a)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (U _ _)] at t
  have h' := Complex.ofReal_injective (mul_left_cancel₀ hne t)
  simpa only [wp_energy] using h'

lemma wp_pair (hu : ngEnergyConserving ![0, 1, 3, 7] e U)
    {j k l p : Fin 4} {a b : Fin m} (hjk : j ≠ k)
    (h₁ : U (j,b) (l,a) ≠ 0) (h₂ : U (k,b) (p,a) ≠ 0) :
    l = j ∧ p = k ∧ e b = e a := by
  have r := wp_support hu h₁
  have s := wp_support hu h₂
  have t : (wpE l : ℝ) + wpE k = wpE p + wpE j := by linarith
  obtain ⟨rfl,rfl⟩ := wp_gaps j k l p hjk (by exact_mod_cast t)
  exact ⟨rfl, rfl, by linarith⟩

noncomputable def wpG (e : Fin m → ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter (ngGround e)

lemma wp_mem (a : Fin m) : a ∈ wpG e ↔ ngGround e a := by
  classical
  simp [wpG]

lemma wp_exists (hm : 0 < m) (e : Fin m → ℝ) : Nonempty ↥(wpG e) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ e
    ⟨⟨0,hm⟩, Finset.mem_univ _⟩
  exact ⟨⟨a, wp_mem a |>.mpr (fun b => ha b (Finset.mem_univ _))⟩⟩

def wpIdx (e : Fin m → ℝ) (j : Fin 4) (a : ↥(wpG e)) := (j, a.val)

noncomputable def wpBlock (e : Fin m → ℝ)
    (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ) (j : Fin 4) :
    Matrix ↥(wpG e) ↥(wpG e) ℂ := U.submatrix (wpIdx e j) (wpIdx e j)

lemma wp_block_short (hu : ngEnergyConserving ![0, 1, 3, 7] e U) (j : Fin 4) :
    wpShort (wpBlock e U j) := by
  have hf : Function.Injective (wpIdx e j) := by
    intro a b h
    exact Subtype.ext (congrArg Prod.snd h)
  have h := mem_unitaryGroup_iff.mp hu.1
  have h' := mem_unitaryGroup_iff'.mp hu.1
  rw [star_eq_conjTranspose] at h h'
  refine ⟨wp_contract U h' hf, ?_⟩
  unfold wpBlock
  rw [conjTranspose_submatrix]
  exact wp_contract Uᴴ (by rw [conjTranspose_conjTranspose, h]) hf

lemma wp_gram (j k : Fin 4) :
    trace (wpBlock e U j * (wpBlock e U k)ᴴ) =
      ∑ b ∈ wpG e, ∑ a ∈ wpG e, U (j,b) (j,a) * star (U (k,b) (k,a)) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, wpBlock,
    submatrix_apply, wpIdx]
  rw [Finset.sum_subtype (wpG e) (p := fun a => a ∈ wpG e) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_subtype (wpG e) (p := fun a => a ∈ wpG e) (fun _ => Iff.rfl)]

lemma wp_inner (e : Fin m → ℝ) (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ)
    (j p : Fin 4) (b a : Fin m) :
    (U * kroneckerMap (· * ·) ngRho ((ngGroundDeg e : ℂ)⁻¹ • ngGroundProj e))
      (j,b) (p,a) =
    if a ∈ wpG e then
      ∑ l, U (j,b) (l,a) * (1 / 4 * (ngGroundDeg e : ℂ)⁻¹) else 0 := by
  classical
  by_cases h : a ∈ wpG e
  · have ha := (wp_mem _).mp h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ngRho,
      ngGroundProj, diagonal_apply, h, ha, mul_ite]
  · have ha := mt (wp_mem (e := e) a).mpr h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ngRho,
      ngGroundProj, diagonal_apply, h, ha, mul_ite]

lemma wp_term (hu : ngEnergyConserving ![0, 1, 3, 7] e U)
    {j k : Fin 4} (hjk : j ≠ k) (b a : Fin m) (ha : a ∈ wpG e) (z : ℂ) :
    (∑ p, (∑ l, U (j,b) (l,a) * z) * star (U (k,b) (p,a))) =
      if b ∈ wpG e then z * (U (j,b) (j,a) * star (U (k,b) (k,a))) else 0 := by
  have zero (p l : Fin 4) (hn : ¬ (l = j ∧ p = k ∧ b ∈ wpG e)) :
      U (j,b) (l,a) * z * star (U (k,b) (p,a)) = 0 := by
    by_cases h₁ : U (j,b) (l,a) = 0
    · simp [h₁]
    by_cases h₂ : U (k,b) (p,a) = 0
    · simp [h₂]
    obtain ⟨hl, hp, he⟩ := wp_pair hu hjk h₁ h₂
    exact (hn ⟨hl, hp, (wp_mem _).mpr (fun c => he.trans_le ((wp_mem _).mp ha c))⟩).elim
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · split
      · ring
      · next h => exact zero _ _ (by simp [h])
    · exact fun l _ hl => zero _ _ (by simp [hl])
    · simp
  · exact fun p _ hp => Finset.sum_eq_zero (fun l _ => zero _ _ (by simp [hp]))
  · simp

lemma wp_out (hu : ngEnergyConserving ![0, 1, 3, 7] e U)
    {j k : Fin 4} (hjk : j ≠ k) :
    ngThermalOut U e ngRho j k = 1 / 4 * (ngGroundDeg e : ℂ)⁻¹ *
      trace (wpBlock e U j * (wpBlock e U k)ᴴ) := by
  rw [wp_gram]
  let z := 1 / 4 * (ngGroundDeg e : ℂ)⁻¹
  let F := fun b a => U (j,b) (j,a) * star (U (k,b) (k,a))
  have row (b : Fin m) :
      (U * kroneckerMap (· * ·) ngRho ((ngGroundDeg e : ℂ)⁻¹ • ngGroundProj e) *
        star U) (j,b) (k,b) = if b ∈ wpG e then z * ∑ a ∈ wpG e, F b a else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, star_eq_conjTranspose]
    simp only [wp_inner, conjTranspose_apply]
    by_cases hb : b ∈ wpG e
    · rw [ite_eq_left hb, Finset.mul_sum, ← Finset.sum_filter_of_ne (p := fun a => a ∈ wpG e)
        (by intro a _ h; by_contra hn; simp [hn] at h)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [ite_eq_left ha]
      exact (wp_term hu hjk b a ha z).trans (ite_eq_left hb)
    · rw [ite_eq_right hb]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a ∈ wpG e
      · simp only [ite_eq_left ha]
        exact (wp_term hu hjk b a ha z).trans (ite_eq_right hb)
      · simp [ha]
  unfold ngThermalOut ngOut
  simp only [row, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.mul_sum, F, z]

lemma wp_perm (σ : Equiv.Perm G) :
    (1 : Matrix G G ℂ).submatrix σ id ∈ unitaryGroup G ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
    conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    submatrix_one_equiv]

lemma wp_flip (j : G) :
    diagonal (fun i => if i = j then (-1 : ℂ) else 1) ∈ unitaryGroup G ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext a b
  rw [Matrix.diagonal_mul, conjTranspose_apply]
  by_cases h : a = b
  · subst b
    by_cases k : a = j <;> simp [k]
  · simp [h, Ne.symm h]

-- Subtract two unitary tests to read off one entry after permuting the rows.
lemma wp_trace_flip (j : G) (B : Matrix G G ℂ) :
    trace B - trace (diagonal (fun i => if i = j then (-1 : ℂ) else 1) * B) =
    2 * B j j := by
  rw [trace, trace, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [Matrix.diagonal_mul, two_mul]
  · intro i _ hi
    simp [Matrix.diagonal_mul, hi]
  · simp

lemma wp_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (h : ¬ ngTraceNormGt A (1 / 10 ^ 8))
    (i j : Fin 4) : ‖A i j‖ ≤ 1 / 10 ^ 8 := by
  have small (W : Matrix (Fin 4) (Fin 4) ℂ) (hw : W ∈ unitaryGroup (Fin 4) ℂ) :
      ‖trace (W * A)‖ ≤ 1 / 10 ^ 8 := le_of_not_gt (fun t => h ⟨W, hw, t⟩)
  let P := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix (Equiv.swap j i) id
  let D := diagonal (fun k => if k = j then (-1 : ℂ) else 1)
  have hP : P ∈ unitaryGroup (Fin 4) ℂ := wp_perm _
  have hD : D * P ∈ unitaryGroup (Fin 4) ℂ :=
    (unitaryGroup (Fin 4) ℂ).mul_mem (wp_flip j) hP
  have h₁ := small P hP
  have h₂ := small _ hD
  rw [Matrix.mul_assoc] at h₂
  have t := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hj : (P * A) j j = A i j := by
    simp [P, Matrix.mul_apply, Matrix.one_apply]
  unfold D at t
  rw [wp_trace_flip, hj, norm_mul, Complex.norm_ofNat] at t
  linarith

lemma wp_unscale {x c : ℂ} {g : ℕ} (hg : 0 < g)
    (h : ‖1 / 4 * (g : ℂ)⁻¹ * x - 1 / 4 * c‖ ≤ 1 / 10 ^ 8) :
    ‖x - (g : ℂ) * c‖ ≤ 1 / 1000000 * (g : ℝ) := by
  have h0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have e : x - (g : ℂ) * c =
      4 * (g : ℂ) * (1 / 4 * (g : ℂ)⁻¹ * x - 1 / 4 * c) := by
    field_simp
  rw [e, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * g)).trans
  linarith [(by positivity : (0 : ℝ) ≤ g)]

lemma wp_close (hu : ngEnergyConserving ![0, 1, 3, 7] e U)
    [Nonempty ↥(wpG e)]
    (h : ¬ ngTraceNormGt (ngThermalOut U e ngRho - (1 / 4 : ℂ) • ngC) (1 / 10 ^ 8))
    {j k : Fin 4} (hjk : j ≠ k) :
    ‖trace (wpBlock e U j * (wpBlock e U k)ᴴ) - (Fintype.card ↥(wpG e) : ℂ) * ngC j k‖
      ≤ 1 / 1000000 * (Fintype.card ↥(wpG e) : ℝ) := by
  apply wp_unscale Fintype.card_pos
  have ha := wp_entry _ h j k
  have he : Fintype.card ↥(wpG e) = ngGroundDeg e := Fintype.card_coe _
  rw [he]
  rw [Matrix.sub_apply, wp_out hu hjk, Matrix.smul_apply, smul_eq_mul] at ha
  exact ha

omit [DecidableEq G] in
lemma wp_zero_pair {A B : Matrix G G ℂ}
    (h : ‖trace (A * Bᴴ) - (Fintype.card G : ℂ) * 0‖ ≤
      1 / 1000000 * (Fintype.card G : ℝ)) :
    wpR A B ≤ 1 / 1000000 * (Fintype.card G : ℝ) ∧
    wpR A (Complex.I • B) ≤ 1 / 1000000 * (Fintype.card G : ℝ) := by
  rw [mul_zero, sub_zero] at h
  refine ⟨(Complex.re_le_norm _).trans h, ?_⟩
  apply (Complex.re_le_norm _).trans
  rw [conjTranspose_smul, Matrix.mul_smul, trace_smul, norm_smul, norm_star,
    Complex.norm_I, one_mul]
  exact h

omit [DecidableEq G] in
lemma wp_real_pair {A B : Matrix G G ℂ} {a : ℝ}
    (h : ‖trace (A * Bᴴ) - (Fintype.card G : ℂ) * (a : ℂ)‖ ≤
      1 / 1000000 * (Fintype.card G : ℝ)) :
    (a - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR A B := by
  have t := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, zero_mul, sub_zero] at t
  unfold wpR
  linarith

omit [DecidableEq G] in
lemma wp_im_pair {A B : Matrix G G ℂ}
    (h : ‖trace (A * Bᴴ) - (Fintype.card G : ℂ) * (-(4 / 5) * Complex.I)‖ ≤
      1 / 1000000 * (Fintype.card G : ℝ)) :
    (4 / 5 - 1 / 1000000) * (Fintype.card G : ℝ) ≤ wpR (Complex.I • A) B := by
  have t := (abs_le.mp ((Complex.abs_im_le_norm _).trans h)).2
  rw [wpR, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.I_mul_re]
  norm_num [Complex.mul_im] at t
  linarith

lemma wp_data :
    ngC 0 1 = 0 ∧ ngC 0 2 = ((3 / 5 : ℝ) : ℂ) ∧ ngC 0 3 = ((3 / 5 : ℝ) : ℂ) ∧
      ngC 1 2 = ((4 / 5 : ℝ) : ℂ) ∧ ngC 1 3 = -(4 / 5) * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ngC, ngB, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, Complex.conj_ofNat]

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm e U hu
  let _ : Nonempty ↥(wpG e) := wp_exists hm e
  by_contra h
  obtain ⟨h01,h02,h03,h12,h13⟩ := wp_data
  have t01 := wp_close hu h (show (0 : Fin 4) ≠ 1 by decide)
  have t02 := wp_close hu h (show (0 : Fin 4) ≠ 2 by decide)
  have t03 := wp_close hu h (show (0 : Fin 4) ≠ 3 by decide)
  have t12 := wp_close hu h (show (1 : Fin 4) ≠ 2 by decide)
  have t13 := wp_close hu h (show (1 : Fin 4) ≠ 3 by decide)
  rw [h01] at t01
  rw [h02] at t02
  rw [h03] at t03
  rw [h12] at t12
  rw [h13] at t13
  obtain ⟨hr, hi⟩ := wp_zero_pair t01
  exact wp_impossible _ _ _ _ (wp_block_short hu 0) (wp_block_short hu 1)
    (wp_block_short hu 2) (wp_block_short hu 3) hr hi (wp_real_pair t02)
    (wp_real_pair t03) (wp_real_pair t12) (wp_im_pair t13)
