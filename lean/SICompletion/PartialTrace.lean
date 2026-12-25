module

public import SICompletion.Basic

/-!
# Partial traces on the cell space and the line-sum seminorm

Cells are pairs `(i, j) : N × N'`. `pTr₁` sums over the second index and `pTr₂` over the first: the two
unnormalized partial traces of Section 3. `lineSum v` is the paper's `L(v)`. Matrix norms are ℓ²
operator norms.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

noncomputable section

variable {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']

/-- The reshape of a cell vector into a matrix. -/
def reshape {R : Type*} (x : N × N' → R) : Matrix N N' R := Matrix.of fun i j => x (i, j)

/-- The partial trace over the second index. -/
def pTr₁ {R : Type*} [AddCommMonoid R] (X : Matrix (N × N') (N × N') R) : Matrix N N R :=
  Matrix.of fun i i' => ∑ j, X (i, j) (i', j)

/-- The partial trace over the first index. -/
def pTr₂ {R : Type*} [AddCommMonoid R] (X : Matrix (N × N') (N × N') R) : Matrix N' N' R :=
  Matrix.of fun j j' => ∑ i, X (i, j) (i, j')

/-- `L(v)`: the largest row or column sum of `|v|` on reshaping. It is zero on empty index types. -/
def lineSum (v : N × N' → ℝ) : ℝ := max (⨆ i, ∑ j, |v (i, j)|) (⨆ j, ∑ i, |v (i, j)|)

omit [DecidableEq N] [DecidableEq N'] in
/-- `T(x yᵀ) = X Yᵀ` or `Xᵀ Y`. -/
theorem pTr_vec {R : Type*} [CommSemiring R] (x y : N × N' → R) :
    pTr₁ (vecMulVec x y) = reshape x * (reshape y)ᵀ ∧
    pTr₂ (vecMulVec x y) = (reshape x)ᵀ * reshape y := by
  refine ⟨?_, ?_⟩
  · ext i i'
    simp [pTr₁, reshape, vecMulVec_apply, Matrix.mul_apply]
  · ext j j'
    simp [pTr₂, reshape, vecMulVec_apply, Matrix.mul_apply]

omit [DecidableEq N] [DecidableEq N'] [Fintype N] in
/-- The first partial trace is a sum of principal submatrices. -/
theorem b_pTr₁_eq_sum {R : Type*} [AddCommMonoid R] (X : Matrix (N × N') (N × N') R) :
    pTr₁ X = ∑ j, X.submatrix (fun i => (i, j)) (fun i => (i, j)) := by
  ext i i'
  simp [pTr₁, Matrix.sum_apply]

omit [DecidableEq N] [DecidableEq N'] [Fintype N'] in
/-- The second partial trace is a sum of principal submatrices. -/
theorem b_pTr₂_eq_sum {R : Type*} [AddCommMonoid R] (X : Matrix (N × N') (N × N') R) :
    pTr₂ X = ∑ i, X.submatrix (fun j => (i, j)) (fun j => (i, j)) := by
  ext j j'
  simp [pTr₂, Matrix.sum_apply]

omit [DecidableEq N] [DecidableEq N'] in
/-- The partial traces are positive maps. -/
theorem pTr_posSemidef {𝕜 : Type*} [RCLike 𝕜] (X : Matrix (N × N') (N × N') 𝕜) (hX : X.PosSemidef) :
    (pTr₁ X).PosSemidef ∧ (pTr₂ X).PosSemidef := by
  rw [b_pTr₁_eq_sum, b_pTr₂_eq_sum]
  exact ⟨posSemidef_sum _ fun _ _ => hX.submatrix _, posSemidef_sum _ fun _ _ => hX.submatrix _⟩

/-- An orthogonal projection has operator norm at most one. -/
theorem b_norm_proj_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] (P : Matrix m m 𝕜)
    (hs : Pᴴ = P) (hP : P * P = P) : ‖P‖ ≤ 1 :=
  IsStarProjection.norm_le P ⟨hP, hs⟩

/-- A principal submatrix has at most the norm of the matrix. -/
theorem b_norm_submatrix_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (X : Matrix n n 𝕜) (e : m → n) (he : Function.Injective e) :
    ‖X.submatrix e e‖ ≤ ‖X‖ := by
  set E : Matrix n m 𝕜 := (1 : Matrix n n 𝕜).submatrix id e with hE
  have h1 : Eᴴ * X * E = X.submatrix e e := by
    ext i i'
    simp [hE, Matrix.mul_apply, Matrix.one_apply, apply_ite (star : 𝕜 → 𝕜)]
  have h2 : Eᴴ * E = 1 := by
    ext i i'
    simp [hE, Matrix.mul_apply, Matrix.one_apply, apply_ite (star : 𝕜 → 𝕜), he.eq_iff, eq_comm]
  have hE1 : ‖E‖ ≤ 1 := by
    have h3 : ‖(1 : Matrix m m 𝕜)‖ ≤ 1 := b_norm_proj_le 1 conjTranspose_one (Matrix.one_mul 1)
    rw [← h2, l2_opNorm_conjTranspose_mul_self] at h3
    nlinarith [norm_nonneg E]
  rw [← h1]
  calc ‖Eᴴ * X * E‖ ≤ ‖Eᴴ * X‖ * ‖E‖ := l2_opNorm_mul _ _
    _ ≤ ‖Eᴴ‖ * ‖X‖ * ‖E‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖X‖ * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = ‖X‖ := by ring

/-- Each partial trace has norm at most the dimension of the traced index. -/
theorem pTr_norm_le {𝕜 : Type*} [RCLike 𝕜] (X : Matrix (N × N') (N × N') 𝕜) :
    ‖pTr₁ X‖ ≤ Fintype.card N' * ‖X‖ ∧ ‖pTr₂ X‖ ≤ Fintype.card N * ‖X‖ := by
  rw [b_pTr₁_eq_sum, b_pTr₂_eq_sum]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => b_norm_submatrix_le X (fun i => (i, j))
      fun _ _ h => (Prod.mk.inj h).1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => b_norm_submatrix_le X (fun j => (i, j))
      fun _ _ h => (Prod.mk.inj h).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `T₁ (B Diag(v) B) = P Diag((∑_j Q_{jj} v_{ij})_i) P` for `B = P ⊗ Q` with `Q` idempotent. -/
theorem pTr₁_compress_diagonal {R : Type*} [CommSemiring R] (P : Matrix N N R) (Q : Matrix N' N' R)
    (hQ : Q * Q = Q) (v : N × N' → R) :
    pTr₁ ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q))
      = P * diagonal (fun i => ∑ j, Q j j * v (i, j)) * P := by
  have hQ' : ∀ b, ∑ j, Q j b * Q b j = Q b b := fun b =>
    calc ∑ j, Q j b * Q b j = (Q * Q) b b := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = Q b b := by rw [hQ]
  ext i i'
  have h : ∀ j, ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q)) (i, j) (i', j)
      = ∑ a, ∑ b, P i a * Q j b * v (a, b) * (P a i' * Q b j) := fun j => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_diagonal, kroneckerMap_apply]
  simp only [pTr₁, Matrix.of_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ j, P i a * Q j b * v (a, b) * (P a i' * Q b j)
        = P i a * v (a, b) * P a i' * ∑ j, Q j b * Q b j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = P i a * (Q b b * v (a, b)) * P a i' := by
          rw [hQ']
          ring

/-- `T₂ (B Diag(v) B) = Q Diag((∑_i P_{ii} v_{ij})_j) Q` for `B = P ⊗ Q` with `P` idempotent. -/
theorem pTr₂_compress_diagonal {R : Type*} [CommSemiring R] (P : Matrix N N R) (Q : Matrix N' N' R)
    (hP : P * P = P) (v : N × N' → R) :
    pTr₂ ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q))
      = Q * diagonal (fun j => ∑ i, P i i * v (i, j)) * Q := by
  have hP' : ∀ a, ∑ i, P i a * P a i = P a a := fun a =>
    calc ∑ i, P i a * P a i = (P * P) a a := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = P a a := by rw [hP]
  ext j j'
  have h : ∀ i, ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q)) (i, j) (i, j')
      = ∑ b, ∑ a, P i a * Q j b * v (a, b) * (P a i * Q b j') := fun i => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [Matrix.mul_diagonal, kroneckerMap_apply]
  simp only [pTr₂, Matrix.of_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ i, P i a * Q j b * v (a, b) * (P a i * Q b j')
        = Q j b * v (a, b) * Q b j' * ∑ i, P i a * P a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = Q j b * (P a a * v (a, b)) * Q b j' := by
          rw [hP']
          ring

omit [DecidableEq N] [DecidableEq N'] in
theorem b_lineSum_nonneg (v : N × N' → ℝ) : 0 ≤ lineSum v :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [DecidableEq N] [DecidableEq N'] in
theorem b_row_le_lineSum (v : N × N' → ℝ) (i : N) : ∑ j, |v (i, j)| ≤ lineSum v :=
  le_max_of_le_left (le_ciSup (f := fun i => ∑ j, |v (i, j)|) (Finite.bddAbove_range _) i)

omit [DecidableEq N] [DecidableEq N'] in
theorem b_col_le_lineSum (v : N × N' → ℝ) (j : N') : ∑ i, |v (i, j)| ≤ lineSum v :=
  le_max_of_le_right (le_ciSup (f := fun j => ∑ i, |v (i, j)|) (Finite.bddAbove_range _) j)

/-- A diagonal entry is at most the operator norm. -/
theorem b_norm_diag_entry_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (X : Matrix m m 𝕜) (a : m) : ‖X a a‖ ≤ ‖X‖ := by
  have h := b_norm_submatrix_le X (fun _ : Unit => a) fun _ _ _ => rfl
  have e : X.submatrix (fun _ : Unit => a) (fun _ : Unit => a) = diagonal fun _ => X a a := by
    ext
    simp
  rwa [e, l2_opNorm_diagonal, pi_norm_const] at h

/-- Compressing a diagonal matrix by a contraction does not increase its bound. -/
theorem b_norm_sandwich_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] (P : Matrix m m 𝕜)
    (f : m → 𝕜) (hP : ‖P‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C) (hf : ‖f‖ ≤ C) :
    ‖P * diagonal f * P‖ ≤ C := by
  calc ‖P * diagonal f * P‖ ≤ ‖P * diagonal f‖ * ‖P‖ := l2_opNorm_mul _ _
    _ ≤ ‖P‖ * ‖diagonal f‖ * ‖P‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ 1 * C * 1 := by
        rw [l2_opNorm_diagonal]
        gcongr
    _ = C := by ring

/-- For orthogonal projections `P`, `Q` both partial traces of `B Diag(v) B` have norm at most `L(v)`.
The sign of `v` is free. -/
theorem pTr_compress_diagonal_norm_le {𝕜 : Type*} [RCLike 𝕜] (P : Matrix N N 𝕜) (Q : Matrix N' N' 𝕜)
    (hPs : Pᴴ = P) (hP : P * P = P) (hQs : Qᴴ = Q) (hQ : Q * Q = Q) (v : N × N' → ℝ) :
    ‖pTr₁ ((P ⊗ₖ Q) * diagonal (fun x => (v x : 𝕜)) * (P ⊗ₖ Q))‖ ≤ lineSum v ∧
    ‖pTr₂ ((P ⊗ₖ Q) * diagonal (fun x => (v x : 𝕜)) * (P ⊗ₖ Q))‖ ≤ lineSum v := by
  have hPn := b_norm_proj_le P hPs hP
  have hQn := b_norm_proj_le Q hQs hQ
  rw [pTr₁_compress_diagonal P Q hQ, pTr₂_compress_diagonal P Q hP]
  constructor
  · refine b_norm_sandwich_le P _ hPn _ (b_lineSum_nonneg v)
      ((pi_norm_le_iff_of_nonneg (b_lineSum_nonneg v)).2 fun i => ?_)
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      (b_row_le_lineSum v i))
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_left (abs_nonneg _) ((b_norm_diag_entry_le Q j).trans hQn)
  · refine b_norm_sandwich_le Q _ hQn _ (b_lineSum_nonneg v)
      ((pi_norm_le_iff_of_nonneg (b_lineSum_nonneg v)).2 fun j => ?_)
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
      (b_col_le_lineSum v j))
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_left (abs_nonneg _) ((b_norm_diag_entry_le P i).trans hPn)

end

end SICompletion

end
