module

public import SICompletion.Basic

/-!
# The certificate norm of Section 1 and the deterministic step of recovery in Theorem 1

`X = U diag(σ) Vᵀ` is the target (`MCThreshold.lowRank`), `S = U Vᵀ` (`MCThreshold.polarFactor`) and
`B H = (1 - U Uᵀ) H (1 - V Vᵀ)` (`MCThreshold.normalProj`). The set `E` is the set of erased (missing)
cells, so the paper's projection `M` onto the missing entries is the restriction to `E`.

* `IsCertificate U V E Z`: `B Z = Z` and `M (S + Z) = 0`.
* `certNorm U V E`: the number `C` of Section 1, the least operator norm of a certificate, with value `∞`
  when there is no certificate.
* `IsCompletionMinimizer X E`, `IsUniqueCompletionMinimizer X E`: `X` minimizes, respectively is the only
  minimizer of, the nuclear norm among the matrices that agree with `X` outside `E`.
* `ErasureGap U V E g`: `g ‖H‖_F² ≤ ⟨H, B H⟩` for every `H` supported on `E`. This is the form in which
  the gap event (8) is used.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped ENNReal

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

/-- A certificate for the erased set `E` (Section 1): a normal matrix `Z` (`B Z = Z`) such that `S + Z`
vanishes on `E`. -/
def IsCertificate (U V : Matrix N K ℝ) (E : Set (N × N)) (Z : Matrix N N ℝ) : Prop :=
  normalProj U V Z = Z ∧ ∀ q ∈ E, (polarFactor U V + Z) q.1 q.2 = 0

/-- The number `C = inf {‖Z‖ : B Z = Z, M (S + Z) = 0}` of Section 1 (Theorem 2), with `inf ∅ = ∞`. -/
def certNorm (U V : Matrix N K ℝ) (E : Set (N × N)) : ℝ≥0∞ :=
  ⨅ (Z : Matrix N N ℝ) (_ : IsCertificate U V E Z), ENNReal.ofReal (opNorm Z)

/-- `X` is a minimizer of the nuclear norm among the matrices that agree with `X` outside the erased set
`E` (the program of Theorem 1). -/
def IsCompletionMinimizer (X : Matrix N N ℝ) (E : Set (N × N)) : Prop :=
  ∀ Y : Matrix N N ℝ, SupportedOn E (Y - X) → nucNorm X ≤ nucNorm Y

/-- `X` is the unique minimizer of the nuclear norm among the matrices that agree with `X` outside the
erased set `E` (Theorem 1). -/
def IsUniqueCompletionMinimizer (X : Matrix N N ℝ) (E : Set (N × N)) : Prop :=
  ∀ Y : Matrix N N ℝ, SupportedOn E (Y - X) → nucNorm Y ≤ nucNorm X → Y = X

/-- The gap on the erased set `E`: `g ‖H‖_F² ≤ ⟨H, B H⟩` for every `H` supported on `E`. It is the form
of the event (8) used in Section 5. -/
def ErasureGap (U V : Matrix N K ℝ) (E : Set (N × N)) (g : ℝ) : Prop :=
  ∀ H : Matrix N N ℝ, SupportedOn E H → g * frobNorm H ^ 2 ≤ frobInner H (normalProj U V H)

/-- A certificate works on every smaller set (Section 5): `C` is monotone in the erased set. -/
theorem certNorm_mono (U V : Matrix N K ℝ) {E E' : Set (N × N)} (h : E ⊆ E') :
    certNorm U V E ≤ certNorm U V E' := by
  sorry

/-- `C < c` exactly when some certificate has operator norm below `c`. For `c ≤ 0` both sides are
false. -/
theorem certNorm_lt_iff (U V : Matrix N K ℝ) (E : Set (N × N)) (c : ℝ) :
    certNorm U V E < ENNReal.ofReal c ↔
      ∃ Z : Matrix N N ℝ, IsCertificate U V E Z ∧ opNorm Z < c := by
  sorry

section Frames

variable [DecidableEq K]

/-- Growth of the nuclear norm in the feasible directions (Section 5, proof of Theorem 1): with a
certificate `Z` of norm at most one and the gap `g` on `E`,
`(1 - ‖Z‖) √g ‖H‖_F ≤ ‖X + H‖_* - ‖X‖_*` for every `H` supported on `E`. No sign condition on `g` is
needed, since `√g = 0` for `g ≤ 0`. -/
theorem nucNorm_growth (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (E : Set (N × N)) (Z : Matrix N N ℝ) (hZ : IsCertificate U V E Z)
    (hZ1 : opNorm Z ≤ 1) (g : ℝ) (hgap : ErasureGap U V E g)
    (H : Matrix N N ℝ) (hH : SupportedOn E H) :
    (1 - opNorm Z) * Real.sqrt g * frobNorm H ≤
      nucNorm (lowRank U V σ + H) - nucNorm (lowRank U V σ) := by
  sorry

/-- The deterministic half of the recovery statement of Theorem 1: if `C < 1` and there is a positive gap
on the erased set, then `X` is the unique minimizer. -/
theorem unique_of_certNorm_lt_one (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k) (E : Set (N × N)) (g : ℝ) (hg : 0 < g)
    (hgap : ErasureGap U V E g) (hC : certNorm U V E < 1) :
    IsUniqueCompletionMinimizer (lowRank U V σ) E := by
  sorry

end Frames

end

end SICompletion

end
