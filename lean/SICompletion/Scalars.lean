module

public import SICompletion.Basic

/-!
# The scalar functions (9), the identities (10) and the contraction (11)

`q = s²` with `s = 1 - k/n` is the fraction of the normal space at the actual rank (not its limit), `ρ = 1 - q`, `p` is the erasure probability, and
`u(z)` is the branch at zero of `u = z (p + (1-p) ρ u)(1 + q u)`, with `λ = p + (1-p) ρ u` and
`ℓ = λ / (p (1 - ρ u))`.
-/

@[expose] public section

namespace SICompletion

open Matrix

noncomputable section

/-- `λ = p + (1-p) ρ u` of (9). -/
def branchLam (p q : ℝ) (u : ℂ) : ℂ := p + (1 - p) * (1 - q) * u

/-- `ℓ = λ / (p (1 - ρ u))` of (9). -/
def branchEll (p q : ℝ) (u : ℂ) : ℂ := branchLam p q u / (p * (1 - (1 - q) * u))

/-- The fixed point equation `u = z (p + (1-p) ρ u)(1 + q u)` of (9). -/
def BranchEq (p q : ℝ) (z u : ℂ) : Prop := u = z * branchLam p q u * (1 + q * u)

/-- The identities (10). Besides `p ≠ 0` and `1 - ρ u ≠ 0`, no nonvanishing assumption is needed. -/
theorem scalar_identities (p q ρ z u lam ℓ h : ℂ) (hρ : ρ = 1 - q)
    (hu : u = z * lam * (1 + q * u)) (hlam : lam = p + (1 - p) * ρ * u)
    (hℓ : ℓ = lam / (p * (1 - ρ * u))) (hh : h = ρ * (1 + q * u))
    (hp : p ≠ 0) (hden : 1 - ρ * u ≠ 0) :
    lam ≠ 0 ∧ ℓ ≠ 0 ∧ 1 - z * lam ≠ 0 ∧ 1 - p + p * ℓ ≠ 0 ∧ 1 - z * h ≠ 0 ∧
    lam = p * ℓ / (1 - p + p * ℓ) ∧
    ℓ = (1 - z * h)⁻¹ ∧
    h * (1 - p + p * ℓ) = ρ / (1 - z * lam) ∧
    p * (1 - lam) * ℓ = (1 - p) * lam := by
  sorry

/-- The matrix identity of (10) for an idempotent `H`: `f = λ (I - z λ H)⁻¹ = p ℓ [I + u (H - ρ I)]`. -/
theorem scalar_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H * H = H)
    (p q ρ z u lam ℓ : ℂ) (hρ : ρ = 1 - q)
    (hu : u = z * lam * (1 + q * u)) (hlam : lam = p + (1 - p) * ρ * u)
    (hℓ : ℓ = lam / (p * (1 - ρ * u))) (hp : p ≠ 0) (hden : 1 - ρ * u ≠ 0) :
    IsUnit (1 - (z * lam) • H) ∧
    lam • (1 - (z * lam) • H)⁻¹ = (p * ℓ) • (1 + u • (H - ρ • (1 : Matrix ι ι ℂ))) := by
  sorry

/-- At radius one: `u₁ = p / (q (1-p))` is a fixed point, and the distance of the left side of (11) from
one is `p (q-p) / (q (1-p)) > 0`. -/
theorem contraction_at_one (p q : ℝ) (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    p / (q * (1 - p))
        = (p + (1 - p) * (1 - q) * (p / (q * (1 - p)))) * (1 + q * (p / (q * (1 - p)))) ∧
    1 - (1 - p) * (1 + (p / (q * (1 - p))) ^ 2 * q * (1 - q)) = p * (q - p) / (q * (1 - p)) ∧
    0 < p * (q - p) / (q * (1 - p)) := by
  sorry

/-- The branch of (9) on a fixed disk of radius `R > 1`, with the contraction (11) and the bounds on the
denominators and on `ℓ`, uniformly for `q` in a compact subinterval of `(p, 1)`. The constants `R`, `δ₀`
and `K` depend only on `p`, `q₀` and `q₁`; the radius `r₀` that singles out the branch may depend on `q`. -/
theorem uniform_branch (p q₀ q₁ : ℝ) (hp : 0 < p) (hpq : p < q₀) (h01 : q₀ ≤ q₁) (hq : q₁ < 1) :
    ∃ R δ₀ K : ℝ, 1 < R ∧ 0 < δ₀ ∧ ∀ q ∈ Set.Icc q₀ q₁, ∃ r₀ : ℝ,
      p / (q * (1 - p)) ≤ r₀ ∧ r₀ ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ R →
        (∃! u : ℂ, ‖u‖ ≤ r₀ ∧ BranchEq p q z u) ∧
        ∀ u : ℂ, ‖u‖ ≤ r₀ → BranchEq p q z u →
          (1 - p) * (1 + ‖u‖ ^ 2 * q * (1 - q)) ≤ 1 - δ₀ ∧
          δ₀ ≤ ‖1 - (1 - (q : ℂ)) * u‖ ∧
          δ₀ ≤ ‖branchLam p q u‖ ∧
          δ₀ ≤ ‖1 - z * branchLam p q u‖ ∧
          δ₀ ≤ ‖branchEll p q u‖ ∧ ‖branchEll p q u‖ ≤ K := by
  sorry

end

end SICompletion

end
