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
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin,
    ← pow_add]
  congr 1
  omega

/-- The block diagonal binary matrix `C` with repeated blocks `[0 1; 1 1]`. -/
def walshC (T' : Type*) [DecidableEq T'] : Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2) :=
  (1 : Matrix T' T' (ZMod 2)) ⊗ₖ !![0, 1; 1, 1]

/-- The three finite indices `0`, `I`, `C`. -/
def walshD (T' : Type*) [DecidableEq T'] : Fin 3 → Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2) :=
  ![0, 1, walshC T']

/-- An explicit right inverse of `C`. -/
theorem c_walshC_mul (T' : Type*) [Fintype T'] [DecidableEq T'] :
    walshC T' * ((1 : Matrix T' T' (ZMod 2)) ⊗ₖ !![1, 1; 1, 0]) = 1 := by
  rw [walshC, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    show !![(0 : ZMod 2), 1; 1, 1] * !![1, 1; 1, 0] = 1 by decide, Matrix.one_kronecker_one]

/-- `C` is invertible over the field with two elements. -/
theorem isUnit_walshC (T' : Type*) [Fintype T'] [DecidableEq T'] : IsUnit (walshC T') := by
  exact IsUnit.of_mul_eq_one _ (c_walshC_mul T')

/-- `I - C` is invertible over the field with two elements. -/
theorem isUnit_one_sub_walshC (T' : Type*) [Fintype T'] [DecidableEq T'] :
    IsUnit (1 - walshC T') := by
  have h : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - !![0, 1; 1, 1] = !![1, 1; 1, 0] := by decide
  have e : 1 - walshC T' = (1 : Matrix T' T' (ZMod 2)) ⊗ₖ !![1, 1; 1, 0] := by
    rw [← h, walshC, ← Matrix.one_kronecker_one (m := T') (n := Fin 2)]
    ext p q
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
  rw [e]
  exact IsUnit.of_mul_eq_one_right _ (c_walshC_mul T')

/-- The difference of any two distinct finite indices is invertible. -/
theorem isUnit_walshD_sub (T' : Type*) [Fintype T'] [DecidableEq T'] {a b : Fin 3} (h : a ≠ b) :
    IsUnit (walshD T' a - walshD T' b) := by
  have h1 := isUnit_walshC T'
  have h2 := isUnit_one_sub_walshC T'
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · change IsUnit (0 - 1 : Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2))
    rw [zero_sub]
    exact isUnit_one.neg
  · change IsUnit (0 - walshC T')
    rw [zero_sub]
    exact h1.neg
  · change IsUnit (1 - 0 : Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2))
    rw [sub_zero]
    exact isUnit_one
  · exact absurd rfl h
  · exact h2
  · change IsUnit (walshC T' - 0)
    rw [sub_zero]
    exact h1
  · change IsUnit (walshC T' - 1)
    rw [← neg_sub]
    exact h2.neg
  · exact absurd rfl h

/-- The left frame `U`: `A_∞ = I` stacked on `A_0`, divided by `√2`. -/
noncomputable def walshU (T' : Type*) [Fintype T'] [DecidableEq T'] :
    Matrix (ExampleRows T') (ExampleIndex T') ℝ :=
  frame 1 (basisA 0)

/-- The right frame `V`: `A_I` stacked on `A_C`, divided by `√2`. -/
noncomputable def walshV (T' : Type*) [Fintype T'] [DecidableEq T'] :
    Matrix (ExampleRows T') (ExampleIndex T') ℝ :=
  frame (basisA 1) (basisA (walshC T'))

/-- `√(4x) = 2√x`, in the form in which the dimension `n = 2m` produces it. -/
theorem c_sqrt_two_two (x : ℝ) : √(2 * (2 * x)) = 2 * √x := by
  rw [← mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 * 2),
    Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]

/-- Halving a number of absolute value `1 / s`. -/
theorem c_abs_half {x s : ℝ} (h : |x| = 1 / s) : |(1 / 2 : ℝ) * x| = 1 / (2 * s) := by
  rw [abs_mul, h, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), div_mul_div_comm, one_mul]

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
  intro n U V
  have hn : n = 2 * Fintype.card (ExampleIndex T') := by
    change Fintype.card (ExampleRows T') = _
    rw [Fintype.card_sum, two_mul]
  have hb : 1 / √(2 * (n : ℝ)) = 1 / (2 * √(Fintype.card (ExampleIndex T') : ℝ)) := by
    rw [hn, Nat.cast_mul, Nat.cast_ofNat, c_sqrt_two_two]
  have h01 : IsUnit ((0 : Matrix (T' × Fin 2) (T' × Fin 2) (ZMod 2)) - 1) := by
    rw [zero_sub]
    exact isUnit_one.neg
  have h0C : IsUnit (0 - walshC T') := by
    rw [zero_sub]
    exact (isUnit_walshC T').neg
  have h1C : IsUnit (1 - walshC T') := isUnit_one_sub_walshC T'
  have hC1 : IsUnit (walshC T' - 1) := by
    rw [← neg_sub]
    exact h1C.neg
  have h1 : (1 : Matrix (ExampleIndex T') (ExampleIndex T') ℝ) * 1ᵀ = 1 := by simp
  have hPU : U * Uᵀ - (1 / 2 : ℝ) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ) =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (1 * (basisA 0)ᵀ)) ((1 / 2 : ℝ) • (basisA 0 * 1ᵀ)) 0 :=
    frame_centered_projection h1 (basisA_orthogonal 0)
  have hPV : V * Vᵀ - (1 / 2 : ℝ) • (1 : Matrix (ExampleRows T') (ExampleRows T') ℝ) =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (basisA 1 * (basisA (walshC T'))ᵀ))
        ((1 / 2 : ℝ) • (basisA (walshC T') * (basisA 1)ᵀ)) 0 :=
    frame_centered_projection (basisA_orthogonal 1) (basisA_orthogonal (walshC T'))
  have hUV : U * Vᵀ = (1 / 2 : ℝ) • Matrix.fromBlocks (1 * (basisA 1)ᵀ)
      (1 * (basisA (walshC T'))ᵀ) (basisA 0 * (basisA 1)ᵀ)
      (basisA 0 * (basisA (walshC T'))ᵀ) :=
    frame_mul_transpose 1 (basisA 0) (basisA 1) (basisA (walshC T'))
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hPU
  rw [Matrix.one_mul, Matrix.one_mul] at hUV
  refine ⟨hn, frame_orthonormal h1 (basisA_orthogonal 0),
    frame_orthonormal (basisA_orthogonal 1) (basisA_orthogonal (walshC T')), ?_, ?_, ?_⟩
  · intro i j
    rw [hPU, hb]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, abs_zero]
      positivity
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      exact (c_abs_half (basisA_entry _ _ _)).le
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact (c_abs_half (basisA_entry _ _ _)).le
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]
      positivity
  · intro i j
    rw [hPV, hb]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, abs_zero]
      positivity
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      exact (c_abs_half (basisA_mul_transpose_entry h1C _ _)).le
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact (c_abs_half (basisA_mul_transpose_entry hC1 _ _)).le
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]
      positivity
  · intro i j
    rw [hUV, hb, Matrix.smul_apply, smul_eq_mul]
    refine c_abs_half ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply]
      exact basisA_entry _ _ _
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
      exact basisA_entry _ _ _
    · simp only [Matrix.fromBlocks_apply₂₁]
      exact basisA_mul_transpose_entry h01 _ _
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact basisA_mul_transpose_entry h0C _ _

/-- In the example `√k / n = 1 / √(2n)`, where `k` is the rank and `n = 2k` the dimension. -/
theorem sqrt_rank_div_dim (T' : Type*) [Fintype T'] [DecidableEq T'] :
    √(Fintype.card (ExampleIndex T') : ℝ) /
        (Fintype.card (ExampleRows T') : ℝ) =
      1 / √(2 * (Fintype.card (ExampleRows T') : ℝ)) := by
  have hk : (0 : ℝ) < Fintype.card (ExampleIndex T') := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card (ExampleRows T') : ℝ) =
      2 * (Fintype.card (ExampleIndex T') : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, two_mul]
  rw [hn, c_sqrt_two_two, div_eq_div_iff (by positivity) (by positivity), one_mul,
    mul_left_comm, Real.mul_self_sqrt hk.le]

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
  intro n k U V
  obtain ⟨hn, _, _, hU, hV, hUV⟩ := explicit_strongly_incoherent T'
  have hk : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := Fintype.card_pos
    exact_mod_cast this
  have hn' : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hn
  have hkn : (k : ℝ) / n = 1 / 2 := by
    rw [hn', div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hb : 1 * √(k : ℝ) / n = 1 / √(2 * (n : ℝ)) := by
    rw [one_mul]
    exact sqrt_rank_div_dim T'
  rw [hkn, hb]
  exact ⟨hU, hV, fun i j => (hUV i j).le⟩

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
  have h16 : Fintype.card (ExampleIndex (Fin 1)) = 16 :=
    (card_exampleIndex (Fin 1)).trans (by decide)
  have h32 : Fintype.card (ExampleRows (Fin 1)) = 32 := by
    rw [Fintype.card_sum]
    omega
  obtain ⟨_, hUo, hVo, hU, hV, hUV⟩ := explicit_strongly_incoherent (Fin 1)
  have hb : 1 / √(2 * (Fintype.card (ExampleRows (Fin 1)) : ℝ)) = 1 / 8 := by
    rw [h32, show (2 : ℝ) * ((32 : ℕ) : ℝ) = 8 * 8 by norm_num,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 8)]
  exact ⟨h16, h32, hUo, hVo, fun i j => (hU i j).trans_eq hb,
    fun i j => (hV i j).trans_eq hb, fun i j => (hUV i j).trans hb⟩

end SICompletion

end
