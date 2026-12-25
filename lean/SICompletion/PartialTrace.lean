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
  sorry

omit [DecidableEq N] [DecidableEq N'] in
/-- The partial traces are positive maps. -/
theorem pTr_posSemidef {𝕜 : Type*} [RCLike 𝕜] (X : Matrix (N × N') (N × N') 𝕜) (hX : X.PosSemidef) :
    (pTr₁ X).PosSemidef ∧ (pTr₂ X).PosSemidef := by
  sorry

/-- Each partial trace has norm at most the dimension of the traced index. -/
theorem pTr_norm_le {𝕜 : Type*} [RCLike 𝕜] (X : Matrix (N × N') (N × N') 𝕜) :
    ‖pTr₁ X‖ ≤ Fintype.card N' * ‖X‖ ∧ ‖pTr₂ X‖ ≤ Fintype.card N * ‖X‖ := by
  sorry

/-- `T₁ (B Diag(v) B) = P Diag((∑_j Q_{jj} v_{ij})_i) P` for `B = P ⊗ Q` with `Q` idempotent. -/
theorem pTr₁_compress_diagonal {R : Type*} [CommSemiring R] (P : Matrix N N R) (Q : Matrix N' N' R)
    (hQ : Q * Q = Q) (v : N × N' → R) :
    pTr₁ ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q))
      = P * diagonal (fun i => ∑ j, Q j j * v (i, j)) * P := by
  sorry

/-- `T₂ (B Diag(v) B) = Q Diag((∑_i P_{ii} v_{ij})_j) Q` for `B = P ⊗ Q` with `P` idempotent. -/
theorem pTr₂_compress_diagonal {R : Type*} [CommSemiring R] (P : Matrix N N R) (Q : Matrix N' N' R)
    (hP : P * P = P) (v : N × N' → R) :
    pTr₂ ((P ⊗ₖ Q) * diagonal v * (P ⊗ₖ Q))
      = Q * diagonal (fun j => ∑ i, P i i * v (i, j)) * Q := by
  sorry

/-- For orthogonal projections `P`, `Q` both partial traces of `B Diag(v) B` have norm at most `L(v)`.
The sign of `v` is free. -/
theorem pTr_compress_diagonal_norm_le {𝕜 : Type*} [RCLike 𝕜] (P : Matrix N N 𝕜) (Q : Matrix N' N' 𝕜)
    (hPs : Pᴴ = P) (hP : P * P = P) (hQs : Qᴴ = Q) (hQ : Q * Q = Q) (v : N × N' → ℝ) :
    ‖pTr₁ ((P ⊗ₖ Q) * diagonal (fun x => (v x : 𝕜)) * (P ⊗ₖ Q))‖ ≤ lineSum v ∧
    ‖pTr₂ ((P ⊗ₖ Q) * diagonal (fun x => (v x : 𝕜)) * (P ⊗ₖ Q))‖ ≤ lineSum v := by
  sorry

end

end SICompletion

end
