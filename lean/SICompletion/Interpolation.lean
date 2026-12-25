module

public import SICompletion.Certificate

/-!
# The interpolation map and the thinned certificate (Section 5)

The cell space is `N × N`, and a matrix `Y` is the vector `cellVec Y`, `(i, j) ↦ Y i j`. In these
coordinates the paper's `B` is `cellB = (1 - U Uᵀ) ⊗ (1 - V Vᵀ)`, `H = 1 - B` is `cellH`, and the diagonal
projection `M` onto the erased cells `I` is `cellMask I`. The interpolation map of Section 5 is
`L = B M (1 - M H M)⁻¹ M`, and `interpCol U V I p` is its column at the cell `p`, reshaped to a matrix.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped ENNReal Kronecker

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

/-- The vectorization of a matrix over the cells, row index first. -/
def cellVec (Y : Matrix N N ℝ) : N × N → ℝ := fun c => Y c.1 c.2

/-- The normal projection `B = P ⊗ Q` on the cell space, `P = 1 - U Uᵀ`, `Q = 1 - V Vᵀ`. -/
def cellB (U V : Matrix N K ℝ) : Matrix (N × N) (N × N) ℝ :=
  (1 - U * Uᵀ) ⊗ₖ (1 - V * Vᵀ)

/-- `H = 1 - B` on the cell space. -/
def cellH (U V : Matrix N K ℝ) : Matrix (N × N) (N × N) ℝ := 1 - cellB U V

/-- The diagonal projection `M` onto the cells of `I`. -/
def cellMask (I : Finset (N × N)) : Matrix (N × N) (N × N) ℝ :=
  diagonal fun c => if c ∈ I then 1 else 0

/-- The interpolation map `L = B M (1 - M H M)⁻¹ M` of Section 5. -/
def interpMap (U V : Matrix N K ℝ) (I : Finset (N × N)) : Matrix (N × N) (N × N) ℝ :=
  cellB U V * cellMask I * (1 - cellMask I * cellH U V * cellMask I)⁻¹ * cellMask I

/-- The column of `L` at the cell `p`, reshaped to a matrix. -/
def interpCol (U V : Matrix N K ℝ) (I : Finset (N × N)) (p : N × N) : Matrix N N ℝ :=
  Matrix.of fun i j => interpMap U V I (i, j) p

/-- `cellB` is the operator `B` of Section 1 in cell coordinates. This fixes the index order. -/
theorem mulVec_cellB (U V : Matrix N K ℝ) (Y : Matrix N N ℝ) :
    cellB U V *ᵥ cellVec Y = cellVec (normalProj U V Y) := by
  sorry

section Frames

variable [DecidableEq K]

/-- On the gap event, `L` is a right inverse on the erased cells with normal range (Section 5):
`1 - M H M` is invertible, `B L = L` and `M L = M`. The set `I` may be empty. -/
theorem interpMap_spec (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g) :
    IsUnit (1 - cellMask I * cellH U V * cellMask I) ∧
      cellB U V * interpMap U V I = interpMap U V I ∧
      cellMask I * interpMap U V I = cellMask I := by
  sorry

/-- An operator norm bound for `L` on the gap event: `‖L x‖² ≤ g⁻¹ ‖x‖²`. Sections 4 and 5 use weaker forms
of it. -/
theorem interpMap_norm (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g) (x : N × N → ℝ) :
    (interpMap U V I *ᵥ x) ⬝ᵥ (interpMap U V I *ᵥ x) ≤ g⁻¹ * (x ⬝ᵥ x) := by
  sorry

/-- The thinned certificate of Section 5. Let `Z₀` be normal with residual `r = S + Z₀` on the initial
erasures `I`, and `Δ = -∑_{p ∈ I} (τ_p - θ) r_p L_p / (1 - θ)`. Then `Z₀ + Δ` is a certificate for the
retained erasures `{q ∈ I : τ_q = 1}`. The paper takes `θ ∈ (0, 1)` and `τ_p ∈ {0, 1}`; the identity needs
only `θ ≠ 1`. -/
theorem thinned_certificate (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g)
    (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀) (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1) :
    IsCertificate U V {q | q ∈ I ∧ τ q = 1}
      (Z₀ + tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) := by
  sorry

/-- The norm step of Section 5: if the approximate certificate `Z₀` has `‖Z₀‖ ≤ c'` and the correction
has `‖Δ‖ < c - c'`, then `C < c` on the retained erasures. -/
theorem certNorm_lt_of_pilot (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g)
    (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀) (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1)
    (c c' : ℝ) (hc' : opNorm Z₀ ≤ c')
    (hΔ : opNorm (tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) < c - c') :
    certNorm U V {q | q ∈ I ∧ τ q = 1} < ENNReal.ofReal c := by
  sorry

/-- The deterministic recovery mechanism of Theorem 1: an approximate certificate of norm at most `c'`
whose correction has norm below `1 - c'` gives unique recovery for every erased set inside the retained
erasures. -/
theorem recovery_of_pilot (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (I : Finset (N × N)) (g : ℝ) (hg : 0 < g)
    (hgap : ErasureGap U V (↑I) g) (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀)
    (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1) (c' : ℝ) (hc' : opNorm Z₀ ≤ c')
    (hΔ : opNorm (tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) < 1 - c')
    (E : Set (N × N)) (hE : E ⊆ {q | q ∈ I ∧ τ q = 1}) :
    IsUniqueCompletionMinimizer (lowRank U V σ) E := by
  sorry

end Frames

end

end SICompletion

end
