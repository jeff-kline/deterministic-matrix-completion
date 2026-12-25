module

public import SICompletion.Scalars
public import SICompletion.Weighted

/-!
# Proposition 6, assuming (15)

The bound (7) with constants that do not depend on the dimension, on the condition that the second
formula of (15) holds with an operator-norm error at most `ε`. The formula (15) itself, which the paper
proves from the entry estimates of Lemma 7, is a hypothesis here.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical

noncomputable section

/-- The averaged coefficient `E T_j D T_j*` of Proposition 6, over all masks. -/
def avgT {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (p : ℝ) (d : N × N' → ℝ) (j : ℕ) :
    Matrix (N × N') (N × N') ℂ :=
  bernE p fun J : Finset (N × N') => termT (kronC P Q) (kronCompl P Q) J j * cdiag d
    * (termT (kronC P Q) (kronCompl P Q) J j)ᴴ

/-- The probability that the gap (8) fails. -/
def gapFail {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (g p : ℝ) : ℝ :=
  bernE p fun J : Finset (N × N') => if HasGap (kronCompl P Q) g J then (0 : ℝ) else 1

/-- Proposition 6 **assuming the second formula of (15)**. Fix the erasure probability `p`, a compact
range `[q₀, q₁]` of `q` inside `(p, 1)` and a gap `g > 0`. There are a radius `R₀ > 1` with
`R₀ (1 - g) < 1`, a tolerance `κ₀ > 0` and a constant `C`, depending only on these, such that for every
`q` in the range the equation (9) has on the disk `‖z‖ ≤ R₀` a root `u z` of smallest modulus, and the
following holds for every radius `R` with `1 < R ≤ R₀` and in every dimension. Let `P`, `Q` be symmetric
projections whose diagonal entries are within `κ₀` of `√q`, let `d ≥ 0`, and suppose (15) holds on the
circle `‖z‖ = R` with operator-norm error at most `ε`. Then for every `j` both partial traces of
`E T_j D T_j*` are at most `C R^{-2j} (L(d) + n ε)`, plus the cost `n ‖d‖_∞ P(gap fails)` of the masks
without the gap.

That the gap (8) fails with small probability is not proved here; the paper takes it from Blanchi's
theorem. The paper's conditions on the size of `d` enter only through `ε` and the last term. -/
theorem prop6_assuming_second_moment (p q₀ q₁ g : ℝ) (hp : 0 < p) (hpq : p < q₀) (h01 : q₀ ≤ q₁)
    (hq : q₁ < 1) (hg : 0 < g) :
    ∃ R₀ κ₀ C : ℝ, 1 < R₀ ∧ R₀ * (1 - g) < 1 ∧ 0 < κ₀ ∧ ∀ q ∈ Set.Icc q₀ q₁, ∃ u : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ ≤ R₀ → BranchEq p q z (u z) ∧ 1 - (1 - (q : ℂ)) * u z ≠ 0 ∧
        ∀ w : ℂ, BranchEq p q z w → w ≠ u z → ‖u z‖ < ‖w‖) ∧
      ∀ R : ℝ, 1 < R → R ≤ R₀ →
      ∀ (N N' : Type) [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
        (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ), IsSymmProj P → IsSymmProj Q →
        (∀ i, |P i i - √q| ≤ κ₀) → (∀ j, |Q j j - √q| ≤ κ₀) →
        ∀ d : N × N' → ℝ, (∀ x, 0 ≤ d x) → ∀ ε : ℝ,
        (∀ z : ℂ, ‖z‖ = R →
          ‖gapY (kronCompl P Q) g p z d
              - mainY (fMat (kronCompl P Q) p (branchEll p q (u z)) (u z) q) p (branchEll p q (u z)) d
                  (fun x => (gapY (kronCompl P Q) g p z d x x).re)‖ ≤ ε) →
        ∀ j : ℕ,
          ‖pTr₁ (avgT P Q p d j)‖
            ≤ C * (R ^ (2 * j))⁻¹ * (lineSum d + max (Fintype.card N : ℝ) (Fintype.card N') * ε)
              + Fintype.card N' * ‖d‖ * gapFail P Q g p ∧
          ‖pTr₂ (avgT P Q p d j)‖
            ≤ C * (R ^ (2 * j))⁻¹ * (lineSum d + max (Fintype.card N : ℝ) (Fintype.card N') * ε)
              + Fintype.card N * ‖d‖ * gapFail P Q g p := by
  sorry

end

end SICompletion

end
