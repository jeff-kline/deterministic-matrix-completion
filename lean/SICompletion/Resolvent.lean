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

/-- `F = M A` is symmetric when `H` is. -/
theorem s_resF_transpose (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι)
    (h : IsUnit (1 - z • (H * mask J))) : (resF H z J)ᵀ = resF H z J := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hr : (1 - z • (H * mask J)) * resA H z J = 1 := Matrix.mul_nonsing_inv _ hd
  have hl : resA H z J * (1 - z • (H * mask J)) = 1 := Matrix.nonsing_inv_mul _ hd
  have hM : (mask J)ᵀ = mask J := diagonal_transpose _
  have ht : (resA H z J)ᵀ * (1 - z • (mask J * H)) = 1 := by
    have := congrArg Matrix.transpose hr
    rwa [transpose_mul, transpose_sub, transpose_one, transpose_smul, transpose_mul, hH, hM]
      at this
  have hc : (1 - z • (mask J * H)) * mask J = mask J * (1 - z • (H * mask J)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have e : mask J * resA H z J = (resA H z J)ᵀ * mask J := by
    calc mask J * resA H z J
        = ((resA H z J)ᵀ * (1 - z • (mask J * H))) * mask J * resA H z J := by
          rw [ht, Matrix.one_mul]
      _ = (resA H z J)ᵀ * (mask J * (1 - z • (H * mask J))) * resA H z J := by
          rw [Matrix.mul_assoc (resA H z J)ᵀ, hc]
      _ = (resA H z J)ᵀ * mask J := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (mask J), hr, Matrix.mul_one]
  unfold resF
  rw [transpose_mul, hM, ← e]

/-- A row of `F = M A`: the row of `A` on the erased cells, zero elsewhere. -/
theorem s_resF_apply (H : Matrix ι ι ℂ) (z : ℂ) (J : Finset ι) (j k : ι) :
    resF H z J j k = (if j ∈ J then 1 else 0) * resA H z J j k := by
  unfold resF mask
  rw [Matrix.diagonal_mul]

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
  have hd₀ := (Matrix.isUnit_iff_isUnit_det _).mp h₀
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁
  have hA₀ : resA H z J * (1 - z • (H * mask J)) = 1 := Matrix.nonsing_inv_mul _ hd₀
  have hA₀' : (1 - z • (H * mask J)) * resA H z J = 1 := Matrix.mul_nonsing_inv _ hd₀
  have hA₁ : resA H z (insert i J) * (1 - z • (H * mask (insert i J))) = 1 :=
    Matrix.nonsing_inv_mul _ hd₁
  have hA₁' : (1 - z • (H * mask (insert i J))) * resA H z (insert i J) = 1 :=
    Matrix.mul_nonsing_inv _ hd₁
  have hM : ∀ J' : Finset ι, (mask J')ᵀ = mask J' := fun J' => diagonal_transpose _
  have ha : resA H z J i i = 1 := by
    have hcol : ∀ k, (1 - z • (H * mask J)) k i = (1 : Matrix ι ι ℂ) k i := by
      intro k
      rw [Matrix.sub_apply, Matrix.smul_apply, mask, Matrix.mul_diagonal]
      simp [hi]
    have h : (resA H z J * (1 - z • (H * mask J))) i i = (resA H z J * (1 : Matrix ι ι ℂ)) i i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hcol k]
    rw [hA₀, Matrix.mul_one, Matrix.one_apply_eq] at h
    exact h.symm
  have hF₁t := s_resF_transpose H hH z (insert i J) h₁
  have hF₀t := s_resF_transpose H hH z J h₀
  have hF₁ : resF H z (insert i J) = (resA H z (insert i J))ᵀ * mask (insert i J) := by
    conv_lhs => rw [← hF₁t]
    unfold resF
    rw [transpose_mul, hM]
  have hT : (resA H z (insert i J))ᵀ * (1 - z • (mask (insert i J) * H)) = 1 := by
    have := congrArg Matrix.transpose hA₁'
    rwa [transpose_mul, transpose_sub, transpose_one, transpose_smul, transpose_mul, hH, hM]
      at this
  have hmid : mask (insert i J) * (1 - z • (H * mask J))
      - (1 - z • (mask (insert i J) * H)) * mask J = mask (insert i J) - mask J := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    abel
  have key : ∀ T B C M₀ M₁ A : Matrix ι ι ℂ, B * A = 1 → T * C = 1 →
      T * (M₁ * B - C * M₀) * A = T * M₁ - M₀ * A := by
    intro T B C M₀ M₁ A hBA hTC
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc T M₁, Matrix.mul_assoc (T * M₁), hBA,
      Matrix.mul_one, ← Matrix.mul_assoc T C, hTC, Matrix.one_mul]
  have hF₀ : resF H z J = mask J * resA H z J := rfl
  have hdiff : resF H z (insert i J) - resF H z J
      = (resA H z (insert i J))ᵀ * (mask (insert i J) - mask J) * resA H z J := by
    rw [← hmid, key _ _ _ _ _ _ hA₀' hT, ← hF₁, ← hF₀]
  have hE : mask (insert i J) - mask J = diagonal fun l => if l = i then (1 : ℂ) else 0 := by
    unfold mask
    rw [diagonal_sub]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simp [hi]
    · simp [hl]
  have h1 : ∀ j k, resF H z (insert i J) j k - resF H z J j k
      = resA H z (insert i J) i j * resA H z J i k := by
    intro j k
    rw [← Matrix.sub_apply, hdiff, hE, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_diagonal]
      simp
    · intro l _ hl
      rw [Matrix.mul_diagonal]
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h2 : ∀ j k, resF H z (insert i J) j k - resF H z J j k
      = resA H z J i j * resA H z (insert i J) i k := by
    intro j k
    have s1 : resF H z (insert i J) j k = resF H z (insert i J) k j :=
      congrFun (congrFun hF₁t k) j
    have s0 : resF H z J j k = resF H z J k j := congrFun (congrFun hF₀t k) j
    rw [s1, s0, h1 k j]
    exact mul_comm _ _
  have hrow₁ : ∀ k, resF H z (insert i J) i k = resA H z (insert i J) i k := by
    intro k
    rw [s_resF_apply]
    simp
  have hrow₀ : ∀ k, resF H z J i k = 0 := by
    intro k
    rw [s_resF_apply]
    simp [hi]
  have hA₁row : ∀ k, resA H z (insert i J) i k
      = resF H z (insert i J) i i * resA H z J i k := by
    intro k
    have h := h1 i k
    rw [hrow₀ k, sub_zero, hrow₁ k] at h
    rw [h, hrow₁ i]
  have hne : resF H z (insert i J) i i ≠ 0 := by
    intro h0
    have h := congrFun (congrFun hA₁ i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hz : ∑ k, resA H z (insert i J) i k * (1 - z • (H * mask (insert i J))) k i = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hA₁row k, h0, zero_mul, zero_mul]
    rw [hz] at h
    exact zero_ne_one h
  refine ⟨ha, ?_, ?_, ?_, hne, ?_⟩
  · ext j k
    rw [Matrix.sub_apply, h2 j k, hA₁row k, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · funext k
    exact hA₁row k
  · funext k
    rw [hrow₁ k]
    exact hA₁row k
  · apply inv_eq_of_mul_eq_one_right
    have hcol : ∀ k, (1 - z • (H * mask (insert i J))) k i
        = (1 : Matrix ι ι ℂ) k i - z * H k i := by
      intro k
      rw [Matrix.sub_apply, Matrix.smul_apply, mask, Matrix.mul_diagonal]
      simp
    have h := congrFun (congrFun hA₁ i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hsum : ∑ k, resA H z (insert i J) i k * (1 - z • (H * mask (insert i J))) k i
        = resF H z (insert i J) i i * (1 - z * (resA H z J * H) i i) := by
      have e1 : ∑ k, resA H z (insert i J) i k * (1 : Matrix ι ι ℂ) k i
          = resF H z (insert i J) i i := by
        rw [← Matrix.mul_apply, Matrix.mul_one, hrow₁ i]
      have e2 : ∑ k, resA H z (insert i J) i k * (z * H k i)
          = resF H z (insert i J) i i * (z * (resA H z J * H) i i) := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hA₁row k]
        ring
      rw [mul_sub, mul_one, ← e2]
      conv_rhs => arg 1; rw [← e1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hcol k, mul_sub]
    rw [hsum] at h
    have hAH : resA H z J * H = H + z • (H * resF H z J * H) := by
      rw [resA_eq H z J h₀, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rwa [hAH] at h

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

/-- The two second-moment identities that follow from (12), with `a = A⁰_{i:}` and `ℓ = F¹_{ii}`:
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
  obtain ⟨ha, hF, -, h4, -, -⟩ := forced_bit H hH z J i hi h₀ h₁
  have h0 : resF H z J i = 0 := by
    funext k
    rw [s_resF_apply]
    simp [hi]
  have hrow : resF H z (insert i J) i = resF H z (insert i J) i i • resA H z J i := h4
  generalize resF H z (insert i J) i i = l at hF hrow ⊢
  have hH₁ : (resF H z (insert i J))ᴴ = (resF H z J)ᴴ
      + star l • vecMulVec (star (resA H z J i)) (star (resA H z J i)) := by
    rw [sub_eq_iff_eq_add'.mp hF, conjTranspose_add, conjTranspose_smul, conjTranspose_vecMulVec]
  have hY : secY H z (insert i J) d i
      = l • ((resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ)
        + (l * star l * ((resA H z J i ᵥ* cdiag d) ⬝ᵥ star (resA H z J i)))
          • star (resA H z J i) := by
    have e : secY H z (insert i J) d i
        = (resF H z (insert i J) i ᵥ* cdiag d) ᵥ* (resF H z (insert i J))ᴴ := rfl
    rw [e, hrow, hH₁, smul_vecMul, smul_vecMul, vecMul_add, vecMul_smul, vecMul_vecMulVec,
      smul_add, smul_smul, smul_smul]
  have hzero : ((resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ) i = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    change _ * star (resF H z J i k) = 0
    rw [h0, Pi.zero_apply, star_zero, mul_zero]
  have hii : secY H z (insert i J) d i i
      = l * star l * ((resA H z J i ᵥ* cdiag d) ⬝ᵥ star (resA H z J i)) := by
    rw [hY, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hzero, smul_zero, zero_add,
      Pi.star_apply, ha, star_one, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hii]
    exact hY
  · have hS : (resA H z J i ᵥ* cdiag d) ⬝ᵥ star (resA H z J i)
        = ∑ j, (‖resA H z J i j‖ : ℂ) ^ 2 * (d j : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cdiag, vecMul_diagonal, Pi.star_apply, ← Complex.mul_conj', starRingEnd_apply]
      ring
    have hl : l * star l = (‖l‖ : ℂ) ^ 2 := by
      rw [← Complex.mul_conj', starRingEnd_apply]
    rw [hii, hS, hl]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  · have e : secY H z J d i = (resF H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ := rfl
    rw [e, h0, zero_vecMul, zero_vecMul]

end

end SICompletion

end
