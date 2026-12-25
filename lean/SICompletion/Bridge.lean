module

public import SICompletion.Interpolation
public import SICompletion.Weighted

/-!
# The real and the complex forms of the interpolation map

`Interpolation.lean` works with real matrices, `Resolvent.lean` with the complex resolvent. The two
statements here identify the gap conditions and the interpolation maps of the two files.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

/-- The two forms of the gap (8) agree for `g ≤ 1`: `g ‖Y‖_F² ≤ ⟨Y, B Y⟩` for every `Y` supported on `I`
exactly when `‖M H M‖ ≤ 1 - g`. (For empty `I` and `g > 1` the first holds and the second does not.) -/
theorem erasureGap_iff_hasGap (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : g ≤ 1) :
    ErasureGap U V (↑I) g ↔ HasGap (kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ)) g I := by
  sorry

/-- The interpolation map `L = B M (I - M H M)⁻¹ M` of Section 5 is `B F(1)` of Section 3. No gap is
assumed: the two matrices to be inverted are singular together. -/
theorem interpMap_eq_resF (U V : Matrix N K ℝ) (I : Finset (N × N)) :
    (interpMap U V I).map Complex.ofReal =
      kronC (1 - U * Uᵀ) (1 - V * Vᵀ) * resF (kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ)) 1 I := by
  sorry

end

end SICompletion

end
