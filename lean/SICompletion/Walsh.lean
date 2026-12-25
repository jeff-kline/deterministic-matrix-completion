module

public import SICompletion.Basic

/-!
# Walsh bases with quadratic phases

The building blocks of the appendix "An explicit half-rank example". The normalized Walsh matrix `W`
is indexed by pairs of bit vectors over a finite type `T` (the paper's `t`-bit vectors, `t = card T`),
and for a binary matrix `D` the basis `A_D` is `W` times the diagonal of the signs `(-1)^(xᵀ D y)`.
The paper's extra index `∞` is the identity matrix.

All statements here are also valid for empty `T`, where the index set has one element.
-/

@[expose] public section

namespace SICompletion

open Matrix Real

/-- The row and column index of the Walsh matrix: pairs of bit vectors indexed by `T`. -/
abbrev WalshIndex (T : Type*) : Type _ := (T → ZMod 2) × (T → ZMod 2)

/-- The sign `(-1)^b` of a bit `b`, as the additive character of `ZMod 2` with values in `ℝ`
determined by the square root of unity `-1`. -/
noncomputable def sgn : AddChar (ZMod 2) ℝ := AddChar.zmodChar 2 (neg_one_sq : (-1 : ℝ) ^ 2 = 1)

/-- The sign of the bit `1` is `-1`. -/
theorem sgn_one : sgn 1 = -1 := by
  sorry

/-- The normalized Walsh matrix: the entry at row `(r, s)` and column `(x, y)` is
`(-1)^(r·x + s·y) / √m`, where `m` is the number of indices. -/
noncomputable def walsh (T : Type*) [Fintype T] [DecidableEq T] :
    Matrix (WalshIndex T) (WalshIndex T) ℝ :=
  Matrix.of fun i j =>
    sgn (i.1 ⬝ᵥ j.1 + i.2 ⬝ᵥ j.2) / √(Fintype.card (WalshIndex T) : ℝ)

/-- The quadratic phase of the binary matrix `D`: the sign `(-1)^(xᵀ D y)` at the column `(x, y)`. -/
noncomputable def phase {T : Type*} [Fintype T] (D : Matrix T T (ZMod 2)) : WalshIndex T → ℝ :=
  fun j => sgn (j.1 ⬝ᵥ (D *ᵥ j.2))

/-- The basis `A_D = W diag((-1)^(xᵀ D y))`. -/
noncomputable def basisA {T : Type*} [Fintype T] [DecidableEq T] (D : Matrix T T (ZMod 2)) :
    Matrix (WalshIndex T) (WalshIndex T) ℝ :=
  walsh T * Matrix.diagonal (phase D)

/-- The normalized Walsh matrix is orthogonal. -/
theorem walsh_orthogonal (T : Type*) [Fintype T] [DecidableEq T] :
    walsh T * (walsh T)ᵀ = 1 := by
  sorry

/-- Every basis `A_D` is orthogonal. -/
theorem basisA_orthogonal {T : Type*} [Fintype T] [DecidableEq T] (D : Matrix T T (ZMod 2)) :
    basisA D * (basisA D)ᵀ = 1 := by
  sorry

/-- If `D - D'` is invertible over the field with two elements, then every entry of `A_D A_{D'}ᵀ`
has absolute value `1 / √m`. -/
theorem basisA_mul_transpose_entry {T : Type*} [Fintype T] [DecidableEq T]
    {D D' : Matrix T T (ZMod 2)} (h : IsUnit (D - D')) (i j : WalshIndex T) :
    |(basisA D * (basisA D')ᵀ) i j| = 1 / √(Fintype.card (WalshIndex T) : ℝ) := by
  sorry

/-- Every entry of `A_D` has absolute value `1 / √m`. This settles the pairs of bases in which one
index is `∞`, that is, one basis is the identity. -/
theorem basisA_entry {T : Type*} [Fintype T] [DecidableEq T] (D : Matrix T T (ZMod 2))
    (i j : WalshIndex T) :
    |basisA D i j| = 1 / √(Fintype.card (WalshIndex T) : ℝ) := by
  sorry

/-- The frame obtained by stacking two square matrices and dividing by `√2`. -/
noncomputable def frame {ι : Type*} (A A' : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) ι ℝ :=
  (√2)⁻¹ • Matrix.fromRows A A'

/-- Stacking two orthogonal matrices and dividing by `√2` gives an orthonormal frame. -/
theorem frame_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℝ}
    (hA : A * Aᵀ = 1) (hA' : A' * A'ᵀ = 1) :
    (frame A A')ᵀ * frame A A' = 1 := by
  sorry

/-- The product of one stacked frame with the transpose of another, in blocks. -/
theorem frame_mul_transpose {ι : Type*} [Fintype ι] (A A' B B' : Matrix ι ι ℝ) :
    frame A A' * (frame B B')ᵀ =
      (1 / 2 : ℝ) • Matrix.fromBlocks (A * Bᵀ) (A * B'ᵀ) (A' * Bᵀ) (A' * B'ᵀ) := by
  sorry

/-- The centered projection of a stacked frame of orthogonal matrices: the diagonal blocks vanish and
the off-diagonal blocks are `A A'ᵀ / 2` and its transpose. -/
theorem frame_centered_projection {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℝ}
    (hA : A * Aᵀ = 1) (hA' : A' * A'ᵀ = 1) :
    frame A A' * (frame A A')ᵀ - (1 / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (A * A'ᵀ)) ((1 / 2 : ℝ) • (A' * Aᵀ)) 0 := by
  sorry

end SICompletion

end
