module

public import SICompletion.Basic

/-!
# The inverse on a set of erased cells, and the effect of forcing one bit

Cells are indexed by a finite type `ι` and `J : Finset ι` is the set of erased cells, so the paper's `M`
is `mask J`. All matrices are complex. The norm `‖·‖` on matrices is Mathlib's ℓ² operator norm, made
available by `open scoped Matrix.Norms.L2Operator`.

Analytic identities use the transpose (no conjugation); second moments use the adjoint `ᴴ`.
"Row `i`" of a matrix `A` is the function `A i : ι → ℂ`.

The paper's `F(z) = M (I - z H M)⁻¹` is `resF H z J` and its `A(z) = I + z H F(z)` is `resA H z J`, defined
as `(I - z H M)⁻¹` (see `resA_eq`). Where `I - z H M` is not invertible, Mathlib's inverse is the zero
matrix; every statement that needs invertibility assumes it.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal mask `M` of the erased cells `J`. -/
def mask (J : Finset ι) : Matrix ι ι ℂ := diagonal fun i => if i ∈ J then 1 else 0

/-- `A(z) = (I - z H M)⁻¹`. -/
def resA (H : Matrix ι ι ℂ) (z : ℂ) (J : Finset ι) : Matrix ι ι ℂ := (1 - z • (H * mask J))⁻¹

/-- `F(z) = M (I - z H M)⁻¹`. -/
def resF (H : Matrix ι ι ℂ) (z : ℂ) (J : Finset ι) : Matrix ι ι ℂ := mask J * resA H z J

/-- The diagonal matrix `D = Diag(d)` of a real vector, as a complex matrix. -/
def cdiag (d : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (d i : ℂ)

/-- The second moment `Y = F D F*` of Section 3.3 ("The deterministic second moment"). -/
def secY (H : Matrix ι ι ℂ) (z : ℂ) (J : Finset ι) (d : ι → ℝ) : Matrix ι ι ℂ :=
  resF H z J * cdiag d * (resF H z J)ᴴ

/-- The gap event (8) for one mask: `‖M H M‖ ≤ 1 - g`. -/
def HasGap (H : Matrix ι ι ℂ) (g : ℝ) (J : Finset ι) : Prop := ‖mask J * H * mask J‖ ≤ 1 - g

/-- Where `I - z H M` is invertible, `(I - z H M)⁻¹ = I + z H F(z)`, the paper's formula for `A(z)`. -/
theorem resA_eq (H : Matrix ι ι ℂ) (z : ℂ) (J : Finset ι) (h : IsUnit (1 - z • (H * mask J))) :
    resA H z J = 1 + z • (H * resF H z J) := by
  have h' := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at h'
  unfold resF resA
  rw [← Matrix.mul_assoc]
  exact sub_eq_iff_eq_add.mp h'

/-- The rank-one inverse formula (12). `H` is symmetric, the cell `i` is absent from `J`, and both forced
states are invertible. With `a` the row `i` of `A` on `J` and `ℓ = F_{ii}` on `insert i J`:
`a_i = 1`, `F¹ - F⁰ = ℓ aᵀ a`, `A¹_{i:} = F¹_{i:} = ℓ a`, `ℓ ≠ 0`, and
`ℓ⁻¹ = 1 - z (H + z H F⁰ H)_{ii}`. -/
theorem forced_bit (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (h₀ : IsUnit (1 - z • (H * mask J))) (h₁ : IsUnit (1 - z • (H * mask (insert i J)))) :
    resA H z J i i = 1 ∧
    resF H z (insert i J) - resF H z J
      = resF H z (insert i J) i i • vecMulVec (resA H z J i) (resA H z J i) ∧
    resA H z (insert i J) i = resF H z (insert i J) i i • resA H z J i ∧
    resF H z (insert i J) i = resF H z (insert i J) i i • resA H z J i ∧
    resF H z (insert i J) i i ≠ 0 ∧
    (resF H z (insert i J) i i)⁻¹ = 1 - z * (H + z • (H * resF H z J * H)) i i := by
  sorry

/-- On the gap (8) the inverse exists for `‖z‖ (1 - g) < 1`, for the mask and for every mask contained
in it. -/
theorem isUnit_of_gap (H : Matrix ι ι ℂ) (g : ℝ) (z : ℂ) (J : Finset ι) (hgap : HasGap H g J)
    (hz : ‖z‖ * (1 - g) < 1) : ∀ J' ⊆ J, IsUnit (1 - z • (H * mask J')) := by
  intro J' hJ'
  have h1 : mask J' * mask J = mask J' := by
    unfold mask
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ J'
    · simp [hi, hJ' hi]
    · simp [hi]
  have h2 : mask J * mask J' = mask J' := by
    refine Eq.trans ?_ h1
    unfold mask
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have h3 : mask J' * mask J' = mask J' := by
    unfold mask
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hM : ‖mask J'‖ ≤ 1 := by
    rw [mask, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    split_ifs <;> simp
  have e : mask J' * (mask J * H * mask J) * mask J' = mask J' * H * mask J' := by
    calc mask J' * (mask J * H * mask J) * mask J'
        = (mask J' * mask J) * H * (mask J * mask J') := by simp only [Matrix.mul_assoc]
      _ = mask J' * H * mask J' := by rw [h1, h2]
  have h0 : 0 ≤ 1 - g := (norm_nonneg _).trans hgap
  have hn : ‖mask J' * H * mask J'‖ ≤ 1 - g := by
    rw [← e]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hM hgap (norm_nonneg _) zero_le_one))
      hM (norm_nonneg _) (mul_nonneg zero_le_one h0)).trans_eq ?_
    rw [one_mul, mul_one]
  have hX : ‖z • (mask J' * H * mask J')‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg z)).trans_lt hz
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hX)
  rw [Matrix.isUnit_iff_isUnit_det]
  have hd : (1 - z • (H * mask J')).det = (1 - z • (mask J' * H * mask J')).det := by
    have e1 : z • (H * mask J') = (z • (H * mask J')) * mask J' := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, h3]
    have e2 : mask J' * (z • (H * mask J')) = z • (mask J' * H * mask J') := by
      rw [Matrix.mul_smul, Matrix.mul_assoc]
    conv_lhs => rw [e1]
    rw [Matrix.det_one_sub_mul_comm, e2]
  rw [hd]
  exact hu

/-- The two second-moment identities that follow from (12):
`Y¹_{i:} = ℓ a D (F⁰)* + Y¹_{ii} ā`, `Y¹_{ii} = |ℓ|² a D a*`, and `Y⁰_{i:} = 0`. -/
theorem forced_bit_second_moment (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι) (i : ι)
    (hi : i ∉ J) (h₀ : IsUnit (1 - z • (H * mask J)))
    (h₁ : IsUnit (1 - z • (H * mask (insert i J)))) (d : ι → ℝ) :
    secY H z (insert i J) d i
      = resF H z (insert i J) i i • ((resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ)
        + secY H z (insert i J) d i i • star (resA H z J i) ∧
    secY H z (insert i J) d i i
      = ((‖resF H z (insert i J) i i‖ ^ 2 * ∑ j, ‖resA H z J i j‖ ^ 2 * d j : ℝ) : ℂ) ∧
    secY H z J d i = 0 := by
  sorry

end

end SICompletion

end
