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
  rw [sgn, AddChar.zmodChar_apply, show (1 : ZMod 2).val = 1 from rfl, pow_one]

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

/-- A bit is `0` or `1`. -/
theorem c_bit (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

/-- The square of a sign is `1`. -/
theorem c_sgn_mul_self (b : ZMod 2) : sgn b * sgn b = 1 := by
  rcases c_bit b with rfl | rfl
  · rw [AddChar.map_zero_eq_one, one_mul]
  · rw [sgn_one]
    norm_num

/-- A sign has absolute value `1`. -/
theorem c_abs_sgn (b : ZMod 2) : |sgn b| = 1 := by
  rcases c_bit b with rfl | rfl
  · rw [AddChar.map_zero_eq_one, abs_one]
  · rw [sgn_one, abs_neg, abs_one]

/-- The sum of the signs of a linear form over all bit vectors. -/
theorem c_sum_sgn {T : Type*} [Fintype T] [DecidableEq T] (v : T → ZMod 2) :
    ∑ x : T → ZMod 2, sgn (v ⬝ᵥ x) =
      if v = 0 then (Fintype.card (T → ZMod 2) : ℝ) else 0 := by
  split_ifs with hv
  · subst hv
    simp [zero_dotProduct, AddChar.map_zero_eq_one]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    have hk1 : v k = 1 := (c_bit (v k)).resolve_left hk
    have h : ∑ x : T → ZMod 2, -sgn (v ⬝ᵥ x) = ∑ x : T → ZMod 2, sgn (v ⬝ᵥ x) := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single k 1)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      rw [dotProduct_add, dotProduct_single, hk1, mul_one,
        AddChar.map_add_eq_mul, sgn_one, mul_neg_one]
    rw [Finset.sum_neg_distrib] at h
    linarith

/-- The sum of the signs of a linear form over all pairs of bit vectors. -/
theorem c_sum_sgn_pair {T : Type*} [Fintype T] [DecidableEq T] (u w : T → ZMod 2) :
    ∑ j : WalshIndex T, sgn (u ⬝ᵥ j.1 + w ⬝ᵥ j.2) =
      if u = 0 ∧ w = 0 then (Fintype.card (WalshIndex T) : ℝ) else 0 := by
  simp only [AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [c_sum_sgn, c_sum_sgn]
  by_cases hu : u = 0 <;> by_cases hw : w = 0 <;> simp [hu, hw, Fintype.card_prod]

/-- The normalized Walsh matrix is orthogonal. -/
theorem walsh_orthogonal (T : Type*) [Fintype T] [DecidableEq T] :
    walsh T * (walsh T)ᵀ = 1 := by
  ext i i'
  have hm : (0 : ℝ) < Fintype.card (WalshIndex T) := by exact_mod_cast Fintype.card_pos
  have hs := Real.mul_self_sqrt hm.le
  have h : ∀ j, walsh T i j * (walsh T)ᵀ j i' =
      sgn ((i.1 + i'.1) ⬝ᵥ j.1 + (i.2 + i'.2) ⬝ᵥ j.2) /
        (Fintype.card (WalshIndex T) : ℝ) := by
    intro j
    simp only [walsh, Matrix.transpose_apply, Matrix.of_apply]
    rw [div_mul_div_comm, hs, ← AddChar.map_add_eq_mul, add_dotProduct, add_dotProduct]
    congr 2
    ring
  have hiff : (i.1 + i'.1 = 0 ∧ i.2 + i'.2 = 0) ↔ i = i' := by
    have h2 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    simp only [Prod.ext_iff, funext_iff, Pi.add_apply, Pi.zero_apply, h2]
  rw [Matrix.mul_apply]
  simp only [h]
  rw [← Finset.sum_div, c_sum_sgn_pair, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · exact div_self hm.ne'
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact zero_div _

/-- Every basis `A_D` is orthogonal. -/
theorem basisA_orthogonal {T : Type*} [Fintype T] [DecidableEq T] (D : Matrix T T (ZMod 2)) :
    basisA D * (basisA D)ᵀ = 1 := by
  have hφ : Matrix.diagonal (phase D) * (Matrix.diagonal (phase D))ᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact c_sgn_mul_self _
  rw [basisA, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal (phase D)), hφ, Matrix.one_mul, walsh_orthogonal]

/-- If `D - D'` is invertible over the field with two elements, then every entry of `A_D A_{D'}ᵀ`
has absolute value `1 / √m`. -/
theorem basisA_mul_transpose_entry {T : Type*} [Fintype T] [DecidableEq T]
    {D D' : Matrix T T (ZMod 2)} (h : IsUnit (D - D')) (i j : WalshIndex T) :
    |(basisA D * (basisA D')ᵀ) i j| = 1 / √(Fintype.card (WalshIndex T) : ℝ) := by
  have hd : IsUnit (D - D').det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hiff : ∀ y, i.1 + j.1 + (D - D') *ᵥ y = 0 ↔ y = (D - D')⁻¹ *ᵥ (i.1 + j.1) := by
    intro y
    have h1 : i.1 + j.1 + (D - D') *ᵥ y = 0 ↔ (D - D') *ᵥ y = i.1 + j.1 := by
      have h2 : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
      rw [funext_iff, funext_iff]
      exact forall_congr' fun k => h2 _ _
    rw [h1]
    constructor
    · intro hy
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
    · intro hy
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have hm : (0 : ℝ) < Fintype.card (WalshIndex T) := by exact_mod_cast Fintype.card_pos
  have hs := Real.mul_self_sqrt hm.le
  have hterm : ∀ z : WalshIndex T, basisA D i z * (basisA D')ᵀ z j =
      sgn ((i.2 + j.2) ⬝ᵥ z.2) * sgn ((i.1 + j.1 + (D - D') *ᵥ z.2) ⬝ᵥ z.1) /
        (Fintype.card (WalshIndex T) : ℝ) := by
    intro z
    have he : (i.2 + j.2) ⬝ᵥ z.2 + (i.1 + j.1 + (D - D') *ᵥ z.2) ⬝ᵥ z.1 =
        i.1 ⬝ᵥ z.1 + i.2 ⬝ᵥ z.2 + z.1 ⬝ᵥ (D *ᵥ z.2) +
          (j.1 ⬝ᵥ z.1 + j.2 ⬝ᵥ z.2 + z.1 ⬝ᵥ (D' *ᵥ z.2)) := by
      have h2 : ∀ a b : ZMod 2, a - b = a + b := by decide
      rw [add_dotProduct, add_dotProduct, add_dotProduct, Matrix.sub_mulVec, sub_dotProduct,
        dotProduct_comm (D *ᵥ z.2), dotProduct_comm (D' *ᵥ z.2), h2]
      ring
    simp only [basisA, Matrix.transpose_apply, Matrix.mul_diagonal, walsh, phase, Matrix.of_apply]
    rw [← AddChar.map_add_eq_mul sgn ((i.2 + j.2) ⬝ᵥ z.2), he]
    simp only [AddChar.map_add_eq_mul]
    rw [show ∀ a b c d s : ℝ, a / s * b * (c / s * d) = a * b * (c * d) / (s * s) by
      intros; ring, hs]
  rw [Matrix.mul_apply]
  simp only [hterm]
  rw [← Finset.sum_div, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.mul_sum, c_sum_sgn, hiff, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hn : (0 : ℝ) < Fintype.card (T → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hmn : (Fintype.card (WalshIndex T) : ℝ) =
      (Fintype.card (T → ZMod 2) : ℝ) * (Fintype.card (T → ZMod 2) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hmn, Real.sqrt_mul_self hn.le, abs_div, abs_mul, c_abs_sgn, one_mul, abs_of_pos hn,
    abs_of_pos (mul_pos hn hn)]
  field_simp

/-- Every entry of `A_D` has absolute value `1 / √m`. This settles the pairs of bases in which one
index is `∞`, that is, one basis is the identity. -/
theorem basisA_entry {T : Type*} [Fintype T] [DecidableEq T] (D : Matrix T T (ZMod 2))
    (i j : WalshIndex T) :
    |basisA D i j| = 1 / √(Fintype.card (WalshIndex T) : ℝ) := by
  rw [basisA, Matrix.mul_diagonal]
  simp only [walsh, phase, Matrix.of_apply]
  rw [abs_mul, abs_div]
  simp only [c_abs_sgn, abs_of_nonneg (Real.sqrt_nonneg _), mul_one]

/-- The frame obtained by stacking two square matrices and dividing by `√2`. -/
noncomputable def frame {ι : Type*} (A A' : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) ι ℝ :=
  (√2)⁻¹ • Matrix.fromRows A A'

/-- The square of the normalizing factor `1 / √2`. -/
theorem c_inv_sqrt_two : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Stacking two orthogonal matrices and dividing by `√2` gives an orthonormal frame. -/
theorem frame_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℝ}
    (hA : A * Aᵀ = 1) (hA' : A' * A'ᵀ = 1) :
    (frame A A')ᵀ * frame A A' = 1 := by
  rw [frame, Matrix.transpose_smul, Matrix.transpose_fromRows, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, c_inv_sqrt_two, Matrix.fromCols_mul_fromRows, mul_eq_one_comm.mp hA,
    mul_eq_one_comm.mp hA', smul_add, ← add_smul]
  norm_num

/-- The product of one stacked frame with the transpose of another, in blocks. -/
theorem frame_mul_transpose {ι : Type*} [Fintype ι] (A A' B B' : Matrix ι ι ℝ) :
    frame A A' * (frame B B')ᵀ =
      (1 / 2 : ℝ) • Matrix.fromBlocks (A * Bᵀ) (A * B'ᵀ) (A' * Bᵀ) (A' * B'ᵀ) := by
  rw [frame, frame, Matrix.transpose_smul, Matrix.transpose_fromRows, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, c_inv_sqrt_two, Matrix.fromRows_mul_fromCols]

/-- The centered projection of a stacked frame of orthogonal matrices: the diagonal blocks vanish and
the off-diagonal blocks are `A A'ᵀ / 2` and its transpose. -/
theorem frame_centered_projection {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℝ}
    (hA : A * Aᵀ = 1) (hA' : A' * A'ᵀ = 1) :
    frame A A' * (frame A A')ᵀ - (1 / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (A * A'ᵀ)) ((1 / 2 : ℝ) • (A' * Aᵀ)) 0 := by
  rw [frame_mul_transpose, hA, hA', ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp

end SICompletion

end
