module

public import SICompletion.PartialTrace

/-!
# General facts on line sums, squared projection kernels and partial traces

Helpers for the weighted estimate of `SICompletion.Weighted`.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

section LineSums

variable {N N' : Type*} [Fintype N] [Fintype N']

theorem b_lineSum_le (v : N × N' → ℝ) (C : ℝ) (hC : 0 ≤ C) (hr : ∀ i, ∑ j, |v (i, j)| ≤ C)
    (hc : ∀ j, ∑ i, |v (i, j)| ≤ C) : lineSum v ≤ C :=
  max_le (Real.iSup_le hr hC) (Real.iSup_le hc hC)

theorem b_lineSum_of_isEmpty_left [IsEmpty N] (v : N × N' → ℝ) : lineSum v = 0 :=
  le_antisymm (b_lineSum_le v 0 le_rfl (fun i => isEmptyElim i) fun j => by simp)
    (b_lineSum_nonneg v)

theorem b_lineSum_of_isEmpty_right [IsEmpty N'] (v : N × N' → ℝ) : lineSum v = 0 :=
  le_antisymm (b_lineSum_le v 0 le_rfl (fun i => by simp) fun j => isEmptyElim j)
    (b_lineSum_nonneg v)

theorem b_lineSum_attained [Nonempty N] [Nonempty N'] (v : N × N' → ℝ) :
    (∃ i, lineSum v = ∑ j, |v (i, j)|) ∨ (∃ j, lineSum v = ∑ i, |v (i, j)|) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ∑ j, |v (i, j)|)
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ∑ i, |v (i, j)|)
  rcases max_choice (⨆ i, ∑ j, |v (i, j)|) (⨆ j, ∑ i, |v (i, j)|) with h | h
  · exact Or.inl ⟨i, h.trans hi.symm⟩
  · exact Or.inr ⟨j, h.trans hj.symm⟩

end LineSums

section Projections

variable {m : Type*} [Fintype m]

/-- The squares of a column of a symmetric idempotent sum to the diagonal entry. -/
theorem b_sum_sq_col (P : Matrix m m ℝ) (hs : Pᵀ = P) (hP : P * P = P) (k : m) :
    ∑ i, P i k ^ 2 = P k k := by
  have h : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hs b) a
  calc ∑ i, P i k ^ 2 = (P * P) k k := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [h k i, sq]
    _ = P k k := by rw [hP]

theorem b_sum_sq_row (P : Matrix m m ℝ) (hs : Pᵀ = P) (hP : P * P = P) (k : m) :
    ∑ i, P k i ^ 2 = P k k := by
  have h : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hs b) a
  rw [← b_sum_sq_col P hs hP k]
  exact Finset.sum_congr rfl fun i _ => by rw [h k i]

theorem b_diag_nonneg (P : Matrix m m ℝ) (hs : Pᵀ = P) (hP : P * P = P) (k : m) : 0 ≤ P k k := by
  rw [← b_sum_sq_col P hs hP k]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Projections

section Kernel

variable {N N' : Type*} [Fintype N] [Fintype N']

/-- A row of the squared kernel of `P ⊗ Q`, applied to a nonnegative array with bounded rows. -/
theorem b_kernel_row (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hPs : Pᵀ = P) (hP : P * P = P)
    (hQs : Qᵀ = Q) (hQ : Q * Q = Q) (s κ : ℝ) (hPd : ∀ i, |P i i - s| ≤ κ)
    (hQd : ∀ j, |Q j j - s| ≤ κ) (y : N × N' → ℝ) (hy : ∀ x, 0 ≤ y x) (L : ℝ)
    (hrow : ∀ i, ∑ j, y (i, j) ≤ L) (i : N) :
    ∑ j, ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * y x' ≤ (s + κ) ^ 2 * L := by
  have hQle : ∀ j, Q j j ≤ s + κ := fun j => by linarith [(abs_le.1 (hQd j)).2]
  have hPle : P i i ≤ s + κ := by linarith [(abs_le.1 (hPd i)).2]
  have h0 : 0 ≤ s + κ := (b_diag_nonneg P hPs hP i).trans hPle
  have hL : 0 ≤ L := (Finset.sum_nonneg fun j _ => hy (i, j)).trans (hrow i)
  have h1 : ∑ j, ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * y x'
      = ∑ x' : N × N', (P i x'.1) ^ 2 * y x' * Q x'.2 x'.2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← b_sum_sq_col Q hQs hQ x'.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ x' : N × N', (P i x'.1) ^ 2 * y x' ≤ (s + κ) * L := by
    rw [Fintype.sum_prod_type]
    calc ∑ i', ∑ j', (P i i') ^ 2 * y (i', j') ≤ ∑ i', (P i i') ^ 2 * L :=
          Finset.sum_le_sum fun i' _ => by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hrow i') (sq_nonneg _)
      _ = P i i * L := by rw [← Finset.sum_mul, b_sum_sq_row P hPs hP i]
      _ ≤ (s + κ) * L := mul_le_mul_of_nonneg_right hPle hL
  rw [h1]
  calc ∑ x' : N × N', (P i x'.1) ^ 2 * y x' * Q x'.2 x'.2
        ≤ ∑ x' : N × N', (P i x'.1) ^ 2 * y x' * (s + κ) :=
          Finset.sum_le_sum fun x' _ =>
            mul_le_mul_of_nonneg_left (hQle x'.2) (mul_nonneg (sq_nonneg _) (hy x'))
    _ = (∑ x' : N × N', (P i x'.1) ^ 2 * y x') * (s + κ) := by rw [Finset.sum_mul]
    _ ≤ (s + κ) * L * (s + κ) := mul_le_mul_of_nonneg_right h2 h0
    _ = (s + κ) ^ 2 * L := by ring

/-- The column form of `b_kernel_row`. -/
theorem b_kernel_col (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hPs : Pᵀ = P) (hP : P * P = P)
    (hQs : Qᵀ = Q) (hQ : Q * Q = Q) (s κ : ℝ) (hPd : ∀ i, |P i i - s| ≤ κ)
    (hQd : ∀ j, |Q j j - s| ≤ κ) (y : N × N' → ℝ) (hy : ∀ x, 0 ≤ y x) (L : ℝ)
    (hcol : ∀ j, ∑ i, y (i, j) ≤ L) (j : N') :
    ∑ i, ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * y x' ≤ (s + κ) ^ 2 * L := by
  have h := b_kernel_row Q P hQs hQ hPs hP s κ hQd hPd (fun x => y x.swap) (fun x => hy _) L
    hcol j
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
  refine Fintype.sum_equiv (Equiv.prodComm N N') _ _ fun x' => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
  ring

/-- The estimate on one maximizing line, `ι` being a row or a column. -/
theorem b_line_le {β α : Type*} [Fintype β] (ι : β → α) (y src e D₀ : α → ℝ) (K : β → ℝ)
    (q w p S ε κ' T L : ℝ) (hD : ∀ x, D₀ x ≤ κ') (hp : p ≤ 1) (hy : ∀ x, 0 ≤ y x)
    (hsrc : ∑ b, |src (ι b)| ≤ S) (he : ∑ b, |e (ι b)| ≤ ε) (hK : ∑ b, K b ≤ T * L)
    (hL : L = ∑ b, y (ι b))
    (heq : ∀ b, y (ι b) = src (ι b) + (1 - p) * ((1 - w ^ 2 * q ^ 2) * y (ι b) + w ^ 2 * K b
      + D₀ (ι b) * y (ι b)) + e (ι b)) :
    L ≤ S + ε + (1 - p) * (1 - w ^ 2 * q ^ 2 + w ^ 2 * T + κ') * L := by
  have h1 : ∑ b, src (ι b) ≤ S := (Finset.sum_le_sum fun _ _ => le_abs_self _).trans hsrc
  have h2 : ∑ b, e (ι b) ≤ ε := (Finset.sum_le_sum fun _ _ => le_abs_self _).trans he
  have h3 : ∑ b, D₀ (ι b) * y (ι b) ≤ κ' * L := by
    rw [hL, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hD _) (hy _)
  have h4 : L = (∑ b, src (ι b)) + (1 - p) * ((1 - w ^ 2 * q ^ 2) * L + w ^ 2 * (∑ b, K b)
      + ∑ b, D₀ (ι b) * y (ι b)) + ∑ b, e (ι b) := by
    conv_lhs => rw [hL, Finset.sum_congr rfl fun b _ => heq b]
    rw [hL]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left hK (sq_nonneg w)
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h5 h3) (sub_nonneg.2 hp)
  linarith

end Kernel

/-- The diagonal of `f Diag(v) fᴴ`. -/
theorem b_sandwich_diag {m : Type*} [Fintype m] [DecidableEq m] (f : Matrix m m ℂ) (v : m → ℝ)
    (x : m) : (f * diagonal (fun i => (v i : ℂ)) * fᴴ) x x
      = ((∑ x', ‖f x x'‖ ^ 2 * v x' : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have h : f x x' * star (f x x') = (‖f x x'‖ : ℂ) ^ 2 := Complex.mul_conj' (f x x')
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul, Complex.ofReal_pow, ← h]
  ring

section PartialTraceLinear

variable {N N' : Type*} [Fintype N] [Fintype N']

omit [Fintype N] in
theorem b_pTr₁_add (X Y : Matrix (N × N') (N × N') ℂ) : pTr₁ (X + Y) = pTr₁ X + pTr₁ Y := by
  ext i i'
  simp [pTr₁, Finset.sum_add_distrib]

omit [Fintype N'] in
theorem b_pTr₂_add (X Y : Matrix (N × N') (N × N') ℂ) : pTr₂ (X + Y) = pTr₂ X + pTr₂ Y := by
  ext j j'
  simp [pTr₂, Finset.sum_add_distrib]

omit [Fintype N] in
theorem b_pTr₁_smul (a : ℂ) (X : Matrix (N × N') (N × N') ℂ) : pTr₁ (a • X) = a • pTr₁ X := by
  ext i i'
  simp [pTr₁, Finset.mul_sum]

omit [Fintype N'] in
theorem b_pTr₂_smul (a : ℂ) (X : Matrix (N × N') (N × N') ℂ) : pTr₂ (a • X) = a • pTr₂ X := by
  ext j j'
  simp [pTr₂, Finset.mul_sum]

end PartialTraceLinear

section ComplexProjections

theorem b_map_conjTranspose {m : Type*} (P : Matrix m m ℝ) (hs : Pᵀ = P) :
    (P.map Complex.ofReal)ᴴ = P.map Complex.ofReal := by
  have h : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hs b) a
  ext a b
  simp [h a b]

theorem b_map_mul_self {m : Type*} [Fintype m] (P : Matrix m m ℝ) (hP : P * P = P) :
    P.map Complex.ofReal * P.map Complex.ofReal = P.map Complex.ofReal := by
  have h := Matrix.map_mul (L := P) (M := P) (f := Complex.ofRealHom)
  rw [hP] at h
  exact h.symm

end ComplexProjections

/-- The norm bound for a scaled sum of two matrices plus an error. -/
theorem b_norm_combo {m : Type*} [Fintype m] [DecidableEq m] (X Y E : Matrix m m ℂ)
    (a c x y r : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) (hE : ‖E‖ ≤ r) :
    ‖(a : ℂ) • (X + (c : ℂ) • Y) + E‖ ≤ a * (x + c * y) + r := by
  have h : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ hE)
  rw [norm_smul, h a ha]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hX ?_)) ha
  rw [norm_smul, h c hc]
  exact mul_le_mul_of_nonneg_left hY hc

end SICompletion

end
