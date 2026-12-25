module

public import SICompletion.Resolvent

/-!
# Averaging over the Bernoulli mask

`bernE p f` is the expectation of `f` over the random set of erased cells, each cell erased independently
with probability `p`. The statements here are exact identities used for (15) and for the row equation (16).
They are not assembled into a proof of (15): the estimates of the error terms are not formalized.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of the set `J` of erased cells: `p^{|J|} (1-p)^{N-|J|}`. -/
def bernW (p : ℝ) (J : Finset ι) : ℝ := p ^ J.card * (1 - p) ^ (Fintype.card ι - J.card)

/-- Expectation over independent Bernoulli(`p`) erasures. -/
def bernE {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (f : Finset ι → E) : E :=
  ∑ J : Finset ι, bernW p J • f J

omit [DecidableEq ι] in
/-- The expectation of a constant is that constant (in particular `E 1 = 1`). -/
theorem bernE_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (x : E) :
    bernE p (fun _ : Finset ι => x) = x := by
  have h : ∑ J : Finset ι, bernW p J = 1 := by
    unfold bernW
    rw [Fintype.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  unfold bernE
  rw [← Finset.sum_smul, h, one_smul]

/-- A sum over all sets, grouped by the value of the bit of cell `i`. -/
theorem s_sum_split {E : Type*} [AddCommMonoid E] (i : ι) (g : Finset ι → E) :
    ∑ J : Finset ι, g J = ∑ K ∈ (Finset.univ.erase i).powerset, (g K + g (insert i K)) := by
  rw [← Finset.powerset_univ]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i _), Finset.sum_add_distrib]

/-- Conditioning on one bit: average the two forced states of cell `i`. -/
theorem bernE_condition {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (i : ι)
    (f : Finset ι → E) :
    bernE p f = bernE p (fun J => p • f (insert i J) + (1 - p) • f (J.erase i)) := by
  unfold bernE
  rw [s_sum_split i, s_sum_split i]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hsub := Finset.mem_powerset.mp hK
  have hiK : i ∉ K := fun h => Finset.notMem_erase i _ (hsub h)
  have hcard : K.card ≤ Fintype.card ι - 1 := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p ^ K.card * (1 - p) ^ (Fintype.card ι - 1 - K.card) := ⟨_, rfl⟩
  have h0 : bernW p K = (1 - p) * w := by
    have e : Fintype.card ι - K.card = (Fintype.card ι - 1 - K.card) + 1 := by omega
    rw [hw, bernW, e, pow_succ]
    ring
  have h1 : bernW p (insert i K) = p * w := by
    have e : Fintype.card ι - (K.card + 1) = Fintype.card ι - 1 - K.card := by omega
    rw [hw, bernW, Finset.card_insert_of_notMem hiK, e, pow_succ]
    ring
  dsimp only
  rw [Finset.insert_eq_of_mem (Finset.mem_insert_self i K), Finset.erase_insert hiK,
    Finset.erase_eq_of_notMem hiK, ← add_smul (bernW p K), h0, h1]
  have hs : (1 - p) * w + p * w = w := by ring
  rw [hs, smul_add, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

/-- The conditional row computation for the first moment, with its error written out. With
`a = A⁰_{i:}`, `ℓ = F¹_{ii}` and `ℓ₀` the scalar satisfying `p (1-λ) ℓ₀ = (1-p) λ`:
`p F¹_{i:} - λ (p A¹_{i:} + (1-p) A⁰_{i:}) = p (1-λ) (ℓ - ℓ₀) a`. -/
theorem bit_average_first (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι) (i : ι)
    (hi : i ∉ J) (h₀ : IsUnit (1 - z • (H * mask J)))
    (h₁ : IsUnit (1 - z • (H * mask (insert i J))))
    (p lam ℓ₀ : ℂ) (hℓ₀ : p * (1 - lam) * ℓ₀ = (1 - p) * lam) :
    p • resF H z (insert i J) i
        - lam • (p • resA H z (insert i J) i + (1 - p) • resA H z J i)
      = (p * (1 - lam) * (resF H z (insert i J) i i - ℓ₀)) • resA H z J i := by
  obtain ⟨-, -, h3, h4, -, -⟩ := forced_bit H hH z J i hi h₀ h₁
  funext k
  have e3 := congrFun h3 k
  have e4 := congrFun h4 k
  rw [Pi.smul_apply, smul_eq_mul] at e3 e4
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [e3, e4]
  linear_combination resA H z J i k * hℓ₀

/-- The conditional row computation behind the row equation (16), with its error written out. The
superscripts 0, 1 are the forced states `J` and `insert i J`, `a = A⁰_{i:}` with entrywise conjugate `ā`,
`ℓ = F¹_{ii}`, `Y = F D F*`, and `ℓ₀` is the scalar satisfying `p (1-λ) ℓ₀ = (1-p) λ`:
`p Y¹_{i:} - λ (p (A¹ D F¹*)_{i:} + (1-p) (A⁰ D F⁰*)_{i:})
  = p (1-λ) (ℓ - ℓ₀) a D F⁰* + p (1-λ) Y¹_{ii} ā`. -/
theorem bit_average_second (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι) (i : ι)
    (hi : i ∉ J) (h₀ : IsUnit (1 - z • (H * mask J)))
    (h₁ : IsUnit (1 - z • (H * mask (insert i J)))) (d : ι → ℝ)
    (p lam ℓ₀ : ℂ) (hℓ₀ : p * (1 - lam) * ℓ₀ = (1 - p) * lam) :
    p • secY H z (insert i J) d i
        - lam • (p • (resA H z (insert i J) * cdiag d * (resF H z (insert i J))ᴴ) i
          + (1 - p) • (resA H z J * cdiag d * (resF H z J)ᴴ) i)
      = (p * (1 - lam) * (resF H z (insert i J) i i - ℓ₀))
            • ((resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ)
        + (p * (1 - lam) * secY H z (insert i J) d i i) • star (resA H z J i) := by
  obtain ⟨-, -, h3, h4, -, -⟩ := forced_bit H hH z J i hi h₀ h₁
  have h34 : resA H z (insert i J) i = resF H z (insert i J) i := h3.trans h4.symm
  have e1 : (resA H z (insert i J) * cdiag d * (resF H z (insert i J))ᴴ) i
      = secY H z (insert i J) d i := by
    unfold secY
    simp only [Matrix.mul_apply_eq_vecMul, h34]
  have e0 : (resA H z J * cdiag d * (resF H z J)ᴴ) i
      = (resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ := by
    simp only [Matrix.mul_apply_eq_vecMul]
  have m1 := (forced_bit_second_moment H hH z J i hi h₀ h₁ d).1
  rw [e1, e0]
  generalize secY H z (insert i J) d i i = y at m1 ⊢
  rw [m1]
  generalize (resA H z J i ᵥ* cdiag d) ᵥ* (resF H z J)ᴴ = w
  generalize resF H z (insert i J) i i = l
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination w k * hℓ₀

/-- The step from the matrix equation for `E Y` to (15). Here `f = λ (I - z λ H)⁻¹` is symmetric and
`p (1-λ) ℓ = (1-p) λ`. `D` is any matrix and `y` any vector. -/
theorem second_moment_solution (H D Ybar Err f : Matrix ι ι ℂ) (y : ι → ℂ) (z p lam ℓ : ℂ)
    (hunit : IsUnit (1 - (z * lam) • H))
    (hf : f = lam • (1 - (z * lam) • H)⁻¹) (hsymm : fᵀ = f)
    (hℓ : p * (1 - lam) * ℓ = (1 - p) * lam) (hlam : lam ≠ 0)
    (heq : (1 - (z * lam) • H) * Ybar
      = lam • (D * fᴴ) + ((1 - lam) / (p * star ℓ)) • (diagonal y * f.map star) + Err) :
    Ybar = f * D * fᴴ + ((1 - p) / (p ^ 2 * ((‖ℓ‖ ^ 2 : ℝ) : ℂ))) • (f * diagonal y * fᴴ)
      + lam⁻¹ • (f * Err) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv : (lam⁻¹ • f) * (1 - (z * lam) • H) = 1 := by
    rw [hf, smul_smul, inv_mul_cancel₀ hlam, one_smul, Matrix.nonsing_inv_mul _ hd]
  have hstar : f.map star = fᴴ := by
    rw [Matrix.conjTranspose, hsymm]
  have hp : p ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul, sub_zero, one_mul] at hℓ
    exact hlam hℓ.symm
  have hc : lam⁻¹ * ((1 - lam) / (p * star ℓ))
      = (1 - p) / (p ^ 2 * ((‖ℓ‖ ^ 2 : ℝ) : ℂ)) := by
    have hn : ((‖ℓ‖ ^ 2 : ℝ) : ℂ) = ℓ * star ℓ := by
      rw [← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]
    rw [hn]
    by_cases hl : ℓ = 0
    · simp [hl]
    have hs : star ℓ ≠ 0 := star_ne_zero.mpr hl
    rw [inv_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hp hs) hlam)
        (mul_ne_zero (pow_ne_zero 2 hp) (mul_ne_zero hl hs))]
    linear_combination (p * star ℓ) * hℓ
  have t1 : (lam⁻¹ • f) * (lam • (D * fᴴ)) = f * D * fᴴ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul,
      Matrix.mul_assoc]
  have t2 : (lam⁻¹ • f) * (((1 - lam) / (p * star ℓ)) • (diagonal y * fᴴ))
      = ((1 - p) / (p ^ 2 * ((‖ℓ‖ ^ 2 : ℝ) : ℂ))) • (f * diagonal y * fᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, Matrix.mul_assoc]
  calc Ybar = ((lam⁻¹ • f) * (1 - (z * lam) • H)) * Ybar := by rw [hinv, Matrix.one_mul]
    _ = (lam⁻¹ • f) * (lam • (D * fᴴ)
          + ((1 - lam) / (p * star ℓ)) • (diagonal y * fᴴ) + Err) := by
        rw [Matrix.mul_assoc, heq, hstar]
    _ = f * D * fᴴ + ((1 - p) / (p ^ 2 * ((‖ℓ‖ ^ 2 : ℝ) : ℂ))) • (f * diagonal y * fᴴ)
          + lam⁻¹ • (f * Err) := by
        rw [Matrix.mul_add, Matrix.mul_add, t1, t2, Matrix.smul_mul]

end

end SICompletion

end
