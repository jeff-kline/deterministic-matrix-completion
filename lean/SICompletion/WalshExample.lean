module

public import SICompletion.Walsh

/-!
# An explicit half-rank example

The appendix of the paper takes an even `t ≥ 2` and `t`-bit vectors. Here the bits are indexed by
`T' × Fin 2`, so that `t = 2 * card T'`: the pair `(b, i)` is position `i` of block `b`. Then
`m = k = 2^(2t)` is the number of Walsh indices and `n = 2m`. The three finite indices are the binary
matrices `0`, `I` and `C`, where `C` repeats the block `[0 1; 1 1]` along the diagonal.

The statements also hold for empty `T'` (`t = 0`, `m = 1`, `n = 2`), a case outside the paper's
family.
-/

@[expose] public section

namespace SICompletion

open Matrix Real
open scoped Kronecker

/-- The Walsh index of the example, of size `m = 2^(2t)` with `t = 2 * card T'`. -/
abbrev ExampleIndex (T' : Type*) : Type _ := WalshIndex (T' × Fin 2)

/-- The row index of the two frames, of size `n = 2m`: two copies of the Walsh index. -/
abbrev ExampleRows (T' : Type*) : Type _ := ExampleIndex T' ⊕ ExampleIndex T'

/-- The number of Walsh indices is `2^(2t)` with `t = 2 * card T'`. -/
theorem card_exampleIndex (T' : Type*) [Fintype T'] [DecidableEq T'] :
    Fintype.card (ExampleIndex T') = 2 ^ (2 * (2 * Fintype.card T')) := by
  sorry

/-- The block diagonal binary matrix `C` with repeated blocks `[0 1; 1 1]`. -/
def walshC (T' : Type*) [DecidableEq T'] : Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2) :=
  (1 : Matrix T' T' (ZMod 2)) ⊗ₖ !![0, 1; 1, 1]

/-- The three finite indices `0`, `I`, `C`. -/
def walshD (T' : Type*) [DecidableEq T'] : Fin 3 → Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2) :=
  ![0, 1, walshC T']

/-- `C` is invertible over the field with two elements. -/
theorem isUnit_walshC (T' : Type*) [Fintype T'] [DecidableEq T'] : IsUnit (walshC T') := by
  sorry

/-- `I - C` is invertible over the field with two elements. -/
theorem isUnit_one_sub_walshC (T' : Type*) [Fintype T'] [DecidableEq T'] :
    IsUnit (1 - walshC T') := by
  sorry

/-- The difference of any two distinct finite indices is invertible. -/
theorem isUnit_walshD_sub (T' : Type*) [Fintype T'] [DecidableEq T'] {a b : Fin 3} (h : a ≠ b) :
    IsUnit (walshD T' a - walshD T' b) := by
  sorry

/-- The left frame `U`: `A_∞ = I` stacked on `A_0`, divided by `√2`. -/
noncomputable def walshU (T' : Type*) [Fintype T'] [DecidableEq T'] :
    Matrix (ExampleRows T') (ExampleIndex T') ℝ :=
  frame 1 (basisA 0)

/-- The right frame `V`: `A_I` stacked on `A_C`, divided by `√2`. -/
noncomputable def walshV (T' : Type*) [Fintype T'] [DecidableEq T'] :
    Matrix (ExampleRows T') (ExampleIndex T') ℝ :=
  frame (basisA 1) (basisA (walshC T'))

/-- The explicit example. With `n = 2m` rows and rank `k = m`: `U` and `V` are orthonormal frames,
every entry of `U Uᵀ - I/2` and `V Vᵀ - I/2` is at most `1 / √(2n)` in absolute value, and every
entry of `U Vᵀ` has absolute value exactly `1 / √(2n)`. -/
theorem explicit_strongly_incoherent (T' : Type*) [Fintype T'] [DecidableEq T'] :
    let n := Fintype.card (ExampleRows T')
    let U := walshU T'
    let V := walshV T'
    n = 2 * Fintype.card (ExampleIndex T') ∧
      Uᵀ * U = 1 ∧
      Vᵀ * V = 1 ∧
      (∀ i j, |(U * Uᵀ - (1 / 2 : ℝ) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ)) i j| ≤ 1 / √(2 * (n : ℝ))) ∧
      (∀ i j, |(V * Vᵀ - (1 / 2 : ℝ) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ)) i j| ≤ 1 / √(2 * (n : ℝ))) ∧
      ∀ i j, |(U * Vᵀ) i j| = 1 / √(2 * (n : ℝ)) := by
  sorry

/-- In the example `√k / n = 1 / √(2n)`, where `k` is the rank and `n = 2k` the dimension. -/
theorem sqrt_rank_div_dim (T' : Type*) [Fintype T'] [DecidableEq T'] :
    √(Fintype.card (ExampleIndex T') : ℝ) /
        (Fintype.card (ExampleRows T') : ℝ) =
      1 / √(2 * (Fintype.card (ExampleRows T') : ℝ)) := by
  sorry

/-- The example satisfies the strong incoherence conditions of Candès and Tao for square matrices
with parameter `μ = 1`: the three quantities are at most `μ √k / n`. -/
theorem explicit_strong_incoherence_mu_one (T' : Type*) [Fintype T'] [DecidableEq T'] :
    let n := Fintype.card (ExampleRows T')
    let k := Fintype.card (ExampleIndex T')
    let U := walshU T'
    let V := walshV T'
    (∀ i j, |(U * Uᵀ - ((k : ℝ) / n) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ)) i j| ≤ 1 * √(k : ℝ) / n) ∧
      (∀ i j, |(V * Vᵀ - ((k : ℝ) / n) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ)) i j| ≤ 1 * √(k : ℝ) / n) ∧
      ∀ i j, |(U * Vᵀ) i j| ≤ 1 * √(k : ℝ) / n := by
  sorry

/-- The smallest member of the paper's family (`t = 2`): `k = 16`, `n = 32`, and the bound is `1/8`. -/
theorem explicit_example_thirtyTwo :
    Fintype.card (ExampleIndex (Fin 1)) = 16 ∧
      Fintype.card (ExampleRows (Fin 1)) = 32 ∧
      (walshU (Fin 1))ᵀ * walshU (Fin 1) = 1 ∧
      (walshV (Fin 1))ᵀ * walshV (Fin 1) = 1 ∧
      (∀ i j, |(walshU (Fin 1) * (walshU (Fin 1))ᵀ -
          (1 / 2 : ℝ) • (1 : Matrix (ExampleRows (Fin 1)) (ExampleRows (Fin 1)) ℝ)) i j| ≤ 1 / 8) ∧
      (∀ i j, |(walshV (Fin 1) * (walshV (Fin 1))ᵀ -
          (1 / 2 : ℝ) • (1 : Matrix (ExampleRows (Fin 1)) (ExampleRows (Fin 1)) ℝ)) i j| ≤ 1 / 8) ∧
      ∀ i j, |(walshU (Fin 1) * (walshV (Fin 1))ᵀ) i j| = 1 / 8 := by
  sorry

end SICompletion

end
