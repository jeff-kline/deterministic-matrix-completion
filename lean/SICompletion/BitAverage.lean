module

public import SICompletion.Resolvent

/-!
# Averaging over the Bernoulli mask

`bernE p f` is the expectation of `f` over the random set of erased cells, each cell erased independently
with probability `p`. The statements here are the exact identities behind (15) and the first row equation (16).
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
  sorry

/-- Conditioning on one bit: average the two forced states of cell `i`. -/
theorem bernE_condition {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℝ) (i : ι)
    (f : Finset ι → E) :
    bernE p f = bernE p (fun J => p • f (insert i J) + (1 - p) • f (J.erase i)) := by
  sorry

/-- The conditional row computation for the first moment, with its error written out. With
`ℓ = F¹_{ii}` and `ℓ₀` the scalar satisfying `p (1-λ) ℓ₀ = (1-p) λ`:
`p F¹_{i:} - λ (p A¹_{i:} + (1-p) A⁰_{i:}) = p (1-λ) (ℓ - ℓ₀) a`. -/
theorem bit_average_first (H : Matrix ι ι ℂ) (hH : Hᵀ = H) (z : ℂ) (J : Finset ι) (i : ι)
    (hi : i ∉ J) (h₀ : IsUnit (1 - z • (H * mask J)))
    (h₁ : IsUnit (1 - z • (H * mask (insert i J))))
    (p lam ℓ₀ : ℂ) (hℓ₀ : p * (1 - lam) * ℓ₀ = (1 - p) * lam) :
    p • resF H z (insert i J) i
        - lam • (p • resA H z (insert i J) i + (1 - p) • resA H z J i)
      = (p * (1 - lam) * (resF H z (insert i J) i i - ℓ₀)) • resA H z J i := by
  sorry

/-- The conditional row computation behind the first row equation (16), with its error written out:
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
  sorry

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
  sorry

end

end SICompletion

end
