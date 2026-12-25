module

public import SICompletion.Certificate

/-!
# The deterministic step of the converse half of Theorem 1 (Section 5)

The subgradients of the nuclear norm at `X = U diag(σ) Vᵀ` with positive `σ` are `S + D` with `D` a normal
contraction. Consequently `X` is a minimizer of the completion program exactly when `C ≤ 1`, and it is not
a minimizer when `C > 1`. That `C > 1` with probability tending to one below the threshold is not formalized. The last two statements show, for one `2 × 2` target of rank one, that `C` can
be on either side of one.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped ENNReal

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

/-- The infimum in `C` is attained when `C ≤ 1`. -/
theorem exists_certificate_of_certNorm_le_one (U V : Matrix N K ℝ) (E : Set (N × N))
    (hC : certNorm U V E ≤ 1) :
    ∃ Z : Matrix N N ℝ, IsCertificate U V E Z ∧ opNorm Z ≤ 1 := by
  sorry

section Frames

variable [DecidableEq K]

/-- The structure of the subgradients of the nuclear norm at `X` (Section 5): a contraction `W` with
`⟨W, X⟩ = ∑ σ_k` is `S` plus a normal contraction. -/
theorem subgradient_structure (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 < σ k) (W : Matrix N N ℝ) (hW : opNorm W ≤ 1)
    (hpair : frobInner W (lowRank U V σ) = ∑ k, σ k) :
    normalProj U V (W - polarFactor U V) = W - polarFactor U V ∧
      opNorm (W - polarFactor U V) ≤ 1 := by
  sorry

/-- `X` is a minimizer of the completion program exactly when `C ≤ 1`. No gap is assumed. This is slightly
stronger than Section 5, which shows that `X` is not a minimizer when `C > 1`, and is the unique one when
`C < 1` and the gap holds. -/
theorem minimizer_iff_certNorm_le_one (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k) (E : Set (N × N)) :
    IsCompletionMinimizer (lowRank U V σ) E ↔ certNorm U V E ≤ 1 := by
  sorry

/-- The deterministic step of the converse half of Theorem 1: if `C > 1`, some feasible matrix has a
smaller nuclear norm than `X`. -/
theorem not_minimizer_of_one_lt_certNorm (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k) (E : Set (N × N)) (hC : 1 < certNorm U V E) :
    ∃ Y : Matrix N N ℝ, SupportedOn E (Y - lowRank U V σ) ∧
      nucNorm Y < nucNorm (lowRank U V σ) := by
  sorry

end Frames

/-- The frame `(3/5, 4/5)ᵀ`, used on both sides in the two instances below. -/
def exFrame : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]

/-- `exFrame` has orthonormal columns. -/
theorem exFrame_orthonormal : exFrameᵀ * exFrame = 1 := by
  sorry

/-- For the frame `(3/5, 4/5)ᵀ` and the erased cell `(0, 0)`, `C = 9/16 < 1`. -/
theorem certNorm_exFrame_zero :
    certNorm exFrame exFrame {(0, 0)} = ENNReal.ofReal (9 / 16) := by
  sorry

/-- For the same frame and the erased cell `(1, 1)`, `C = 16/9 > 1`. -/
theorem certNorm_exFrame_one :
    certNorm exFrame exFrame {(1, 1)} = ENNReal.ofReal (16 / 9) := by
  sorry

end

end SICompletion

end
