module

public import SICompletion.BitAverage
public import SICompletion.CircleLemmas
public import SICompletion.PartialTrace
public import SICompletion.Scalars

/-!
# The weighted estimate for the inverse (Proposition 6)

`P` and `Q` are real symmetric idempotents, `B = P ⊗ Q` (`kronC`) and `H = I - B` (`kronCompl`). The
parameter `q` is free in the algebra; the paper takes `q = s²` with `s` the common approximate diagonal
of `P` and `Q`, and `ρ = 1 - q`. Matrix norms are ℓ² operator norms.

`prop6_of_approx` is Proposition 6 **assuming the second formula of (15)**: the approximation of the
averaged second moment is a hypothesis, and no probabilistic estimate is proved here.
-/

@[expose] public section

namespace SICompletion

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical

noncomputable section

variable {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']

/-- `P` is a real orthogonal projection. -/
def IsSymmProj {m : Type*} [Fintype m] (P : Matrix m m ℝ) : Prop := Pᵀ = P ∧ P * P = P

/-- `B = P ⊗ Q` as a complex matrix on the cell space. -/
def kronC (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) : Matrix (N × N') (N × N') ℂ :=
  (P ⊗ₖ Q).map Complex.ofReal

/-- `H = I - P ⊗ Q`. -/
def kronCompl (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) : Matrix (N × N') (N × N') ℂ := 1 - kronC P Q

/-- The diagonal term `D₀` of the squared kernel: `-2 (Re u + |u|² q)(P_{ii} Q_{jj} - q)`. -/
def kerD (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (u : ℂ) (q : ℝ) (x : N × N') : ℝ :=
  -2 * (u.re + ‖u‖ ^ 2 * q) * (P x.1 x.1 * Q x.2 x.2 - q)

/-- `f = p ℓ [I + u (H - ρ I)]` of (10), with `ρ = 1 - q`. -/
def fMat {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (p : ℝ) (ℓ u : ℂ) (q : ℝ) : Matrix ι ι ℂ :=
  ((p : ℂ) * ℓ) • (1 + u • (H - (1 - (q : ℂ)) • (1 : Matrix ι ι ℂ)))

/-- The main term `f D f* + (1-p)/(p² |ℓ|²) f Diag(y) f*` of the second formula of (15). -/
def mainY {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Matrix ι ι ℂ) (p : ℝ) (ℓ : ℂ) (d y : ι → ℝ) :
    Matrix ι ι ℂ :=
  f * cdiag d * fᴴ + (((1 - p) / (p ^ 2 * ‖ℓ‖ ^ 2) : ℝ) : ℂ) • (f * cdiag y * fᴴ)

/-- The squared entry magnitudes of `I + u (H - ρ I)`. No property of `P` or `Q` is used. -/
theorem kernel_sq (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (u : ℂ) (q : ℝ) (x y : N × N') :
    ‖(1 + u • (kronCompl P Q - (1 - (q : ℂ)) • (1 : Matrix (N × N') (N × N') ℂ))) x y‖ ^ 2
      = (1 - ‖u‖ ^ 2 * q ^ 2) * (if x = y then 1 else 0)
        + ‖u‖ ^ 2 * (P x.1 y.1) ^ 2 * (Q x.2 y.2) ^ 2
        + kerD P Q u q x * (if x = y then 1 else 0) := by
  sorry

omit [DecidableEq N] [DecidableEq N'] in
/-- The maximizing-line argument of the proof of Proposition 6. The coefficient `1 - w² q²` of the
identity may be negative; `w` stands for `|u|`. -/
theorem lineSum_contraction (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : IsSymmProj P)
    (hQ : IsSymmProj Q) (s κ κ' q w p S ε : ℝ) (hPd : ∀ i, |P i i - s| ≤ κ)
    (hQd : ∀ j, |Q j j - s| ≤ κ) (D₀ src e y : N × N' → ℝ) (hD : ∀ x, D₀ x ≤ κ') (hp : p ≤ 1)
    (hy : ∀ x, 0 ≤ y x) (hsrc : lineSum src ≤ S) (he : lineSum e ≤ ε)
    (heq : ∀ x, y x = src x + (1 - p) * ((1 - w ^ 2 * q ^ 2) * y x
      + w ^ 2 * (∑ x' : N × N', (P x.1 x'.1) ^ 2 * (Q x.2 x'.2) ^ 2 * y x') + D₀ x * y x) + e x) :
    lineSum y ≤ S + ε + (1 - p) * (1 - w ^ 2 * q ^ 2 + w ^ 2 * (s + κ) ^ 2 + κ') * lineSum y := by
  sorry

/-- The bound for `L(y)` in the proof of Proposition 6:
`(p² |ℓ|² A L(d) + n ε) / δ`, with `A = max(0, 1 - |u|² q² + κ') + |u|² (s+κ)²`. -/
def lineBound (p : ℝ) (ℓ u : ℂ) (q s κ κ' δ ε Ld n : ℝ) : ℝ :=
  (p ^ 2 * ‖ℓ‖ ^ 2 * (max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') + ‖u‖ ^ 2 * (s + κ) ^ 2) * Ld + n * ε) / δ

/-- The deterministic core of Proposition 6. Here `y = diag Ybar` is nonnegative, `Ybar` satisfies the
second formula of (15) with an error of operator norm at most `ε`, and the contraction (11) holds with
margin `δ` including the diagonal errors `κ`, `κ'`. -/
theorem weighted_second_moment_bound (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : IsSymmProj P)
    (hQ : IsSymmProj Q) (s κ κ' q p δ ε : ℝ) (ℓ u : ℂ) (hPd : ∀ i, |P i i - s| ≤ κ)
    (hQd : ∀ j, |Q j j - s| ≤ κ) (hκ' : ∀ x, kerD P Q u q x ≤ κ') (hp : 0 < p) (hp1 : p ≤ 1)
    (hℓ : ℓ ≠ 0) (hδ : 0 < δ)
    (hcontr : (1 - p) * (1 - ‖u‖ ^ 2 * q ^ 2 + ‖u‖ ^ 2 * (s + κ) ^ 2 + κ') ≤ 1 - δ)
    (d y : N × N' → ℝ) (Ybar Err : Matrix (N × N') (N × N') ℂ)
    (hY : Ybar = mainY (fMat (kronCompl P Q) p ℓ u q) p ℓ d y + Err)
    (hdiag : ∀ x, Ybar x x = (y x : ℂ)) (hy : ∀ x, 0 ≤ y x) (hErr : ‖Err‖ ≤ ε) :
    lineSum y ≤ lineBound p ℓ u q s κ κ' δ ε (lineSum d)
        (max (Fintype.card N : ℝ) (Fintype.card N')) ∧
    ‖pTr₁ (kronC P Q * Ybar * kronC P Q)‖
      ≤ ‖(p : ℂ) * ℓ * (1 - (1 - (q : ℂ)) * u)‖ ^ 2 * (lineSum d
          + (1 - p) / (p ^ 2 * ‖ℓ‖ ^ 2) * lineBound p ℓ u q s κ κ' δ ε (lineSum d)
              (max (Fintype.card N : ℝ) (Fintype.card N')))
        + Fintype.card N' * ε ∧
    ‖pTr₂ (kronC P Q * Ybar * kronC P Q)‖
      ≤ ‖(p : ℂ) * ℓ * (1 - (1 - (q : ℂ)) * u)‖ ^ 2 * (lineSum d
          + (1 - p) / (p ^ 2 * ‖ℓ‖ ^ 2) * lineBound p ℓ u q s κ κ' δ ε (lineSum d)
              (max (Fintype.card N : ℝ) (Fintype.card N')))
        + Fintype.card N * ε := by
  sorry

/-- The rank-half projection on two coordinates, for the instance below. -/
def halfProj : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- The hypotheses of `weighted_second_moment_bound` hold together with `u ≠ 0`: `P = Q = halfProj`,
`s = 1/2`, `q = 1/4`, `p = 1/8`, `z = 1`, so that `u = 4/7` and `ℓ = 7`; `d = 1`, `y = 91/8`,
`Err = 0`, `κ = κ' = 0` and `δ = 1/14`. -/
theorem weighted_instance :
    IsSymmProj halfProj ∧ (∀ i, |halfProj i i - 1 / 2| ≤ 0) ∧
    (∀ x, kerD halfProj halfProj (4 / 7) (1 / 4) x ≤ 0) ∧
    (1 - 1 / 8 : ℝ) * (1 - ‖(4 / 7 : ℂ)‖ ^ 2 * (1 / 4) ^ 2
        + ‖(4 / 7 : ℂ)‖ ^ 2 * (1 / 2 + 0) ^ 2 + 0) ≤ 1 - 1 / 14 ∧
    ∀ x, mainY (fMat (kronCompl halfProj halfProj) (1 / 8) 7 (4 / 7) (1 / 4)) (1 / 8) 7
        (fun _ => 1) (fun _ => 91 / 8) x x = ((91 / 8 : ℝ) : ℂ) := by
  sorry

/-- The series term `T_j = B M (H M)^j`. -/
def termT {ι : Type*} [Fintype ι] [DecidableEq ι] (B H : Matrix ι ι ℂ) (J : Finset ι) (j : ℕ) :
    Matrix ι ι ℂ :=
  B * mask J * (H * mask J) ^ j

/-- Coefficient extraction on the circle `‖z‖ = R`, first partial trace: for a nonnegative combination
over masks that have the gap, a bound for the average of `B F D F* B*` on the circle bounds every
coefficient `R^{2j} T_j D T_j*`. -/
theorem coefficient_bound_of_circle₁ (B H : Matrix (N × N') (N × N') ℂ) (g R C : ℝ)
    (G : Finset (Finset (N × N'))) (w : Finset (N × N') → ℝ) (hw : ∀ J ∈ G, 0 ≤ w J)
    (hgap : ∀ J ∈ G, HasGap H g J) (hR : 0 < R) (hRg : R * (1 - g) < 1) (d : N × N' → ℝ)
    (hd : ∀ x, 0 ≤ d x)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖pTr₁ (∑ J ∈ G, w J • (B * secY H z J d * Bᴴ))‖ ≤ C) (j : ℕ) :
    R ^ (2 * j) * ‖pTr₁ (∑ J ∈ G, w J • (termT B H J j * cdiag d * (termT B H J j)ᴴ))‖ ≤ C := by
  exact s_coeff (fun (n : N) (k : N') => (n, k)) B H g R C G w hw hgap hR hRg d hd hC j

/-- Coefficient extraction on the circle `‖z‖ = R`, second partial trace. -/
theorem coefficient_bound_of_circle₂ (B H : Matrix (N × N') (N × N') ℂ) (g R C : ℝ)
    (G : Finset (Finset (N × N'))) (w : Finset (N × N') → ℝ) (hw : ∀ J ∈ G, 0 ≤ w J)
    (hgap : ∀ J ∈ G, HasGap H g J) (hR : 0 < R) (hRg : R * (1 - g) < 1) (d : N × N' → ℝ)
    (hd : ∀ x, 0 ≤ d x)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖pTr₂ (∑ J ∈ G, w J • (B * secY H z J d * Bᴴ))‖ ≤ C) (j : ℕ) :
    R ^ (2 * j) * ‖pTr₂ (∑ J ∈ G, w J • (termT B H J j * cdiag d * (termT B H J j)ᴴ))‖ ≤ C := by
  exact s_coeff (fun (n : N') (k : N) => (k, n)) B H g R C G w hw hgap hR hRg d hd hC j

/-- The expectation restricted to the gap event (8): masks without the gap contribute zero. It is not
renormalized. -/
def gapE {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (H : Matrix ι ι ℂ) (g p : ℝ) (f : Finset ι → E) : E :=
  bernE p fun J => if HasGap H g J then f J else 0

/-- The averaged second moment `E[1_G F(z) D F(z)*]`. -/
def gapY {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (g p : ℝ) (z : ℂ) (d : ι → ℝ) :
    Matrix ι ι ℂ :=
  gapE H g p fun J => secY H z J d

/-- The coefficient of `L(d)` in `prop6_of_approx`. -/
def prop6C₁ (p K q s κ κ' δ : ℝ) : ℝ :=
  p ^ 2 * K ^ 2 * (1 + K * |1 - q|) ^ 2
    * (1 + (1 - p) * (max 0 (1 + κ') + K ^ 2 * (s + κ) ^ 2) / δ)

/-- The coefficient of `n ε` in `prop6_of_approx`. -/
def prop6C₂ (p K q δ : ℝ) : ℝ := (1 - p) * (1 + K * |1 - q|) ^ 2 / δ + 1

/-- Proposition 6, bound (7), **assuming the second formula of (15)** with an operator-norm error at most
`ε` on the circle `‖z‖ = R`, for the average restricted to the gap event, with `y = diag E Y`. The scalar
functions `ℓ`, `u` are any functions that are bounded by `K` on the circle and satisfy the contraction
(11) with margin `δ`. The constants depend only on `p, K, q, s, κ, κ', δ`. The masks without the gap are
not included here; see `restore_off_gap`. -/
theorem prop6_of_approx (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : IsSymmProj P)
    (hQ : IsSymmProj Q) (s κ κ' q p g R K δ ε : ℝ) (ℓ u : ℂ → ℂ) (hPd : ∀ i, |P i i - s| ≤ κ)
    (hQd : ∀ j, |Q j j - s| ≤ κ) (hp : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R) (hRg : R * (1 - g) < 1)
    (hδ : 0 < δ) (hℓ : ∀ z : ℂ, ‖z‖ = R → ℓ z ≠ 0) (hℓK : ∀ z : ℂ, ‖z‖ = R → ‖ℓ z‖ ≤ K)
    (huK : ∀ z : ℂ, ‖z‖ = R → ‖u z‖ ≤ K)
    (hκ' : ∀ z : ℂ, ‖z‖ = R → ∀ x, kerD P Q (u z) q x ≤ κ')
    (hcontr : ∀ z : ℂ, ‖z‖ = R →
      (1 - p) * (1 - ‖u z‖ ^ 2 * q ^ 2 + ‖u z‖ ^ 2 * (s + κ) ^ 2 + κ') ≤ 1 - δ)
    (d : N × N' → ℝ) (hd : ∀ x, 0 ≤ d x)
    (h15 : ∀ z : ℂ, ‖z‖ = R →
      ‖gapY (kronCompl P Q) g p z d
          - mainY (fMat (kronCompl P Q) p (ℓ z) (u z) q) p (ℓ z) d
              (fun x => (gapY (kronCompl P Q) g p z d x x).re)‖ ≤ ε)
    (j : ℕ) :
    R ^ (2 * j) * ‖pTr₁ (gapE (kronCompl P Q) g p fun J =>
        termT (kronC P Q) (kronCompl P Q) J j * cdiag d
          * (termT (kronC P Q) (kronCompl P Q) J j)ᴴ)‖
      ≤ prop6C₁ p K q s κ κ' δ * lineSum d
        + prop6C₂ p K q δ * (max (Fintype.card N : ℝ) (Fintype.card N') * ε) ∧
    R ^ (2 * j) * ‖pTr₂ (gapE (kronCompl P Q) g p fun J =>
        termT (kronC P Q) (kronCompl P Q) J j * cdiag d
          * (termT (kronC P Q) (kronCompl P Q) J j)ᴴ)‖
      ≤ prop6C₁ p K q s κ κ' δ * lineSum d
        + prop6C₂ p K q δ * (max (Fintype.card N : ℝ) (Fintype.card N') * ε) := by
  sorry

/-- The hypotheses of `prop6_of_approx` hold together: `P = Q = 1` on one point, so `H = 0` and every
mask has the gap with `g = 1`; `u = 0`, `ℓ = 1`, `s = q = 1`, `R = 2`, `K = 1`, `κ = κ' = 0`, `δ = p`,
and (15) is exact (`ε = 0`). This shows only that the hypotheses are consistent: `q = 1` is outside the
paper's range, and `u = 0` is not the branch (9) there. -/
theorem prop6_instance (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (d : Fin 1 × Fin 1 → ℝ) :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsSymmProj P ∧ (∀ i, |P i i - 1| ≤ 0) ∧ (∀ x, kerD P P 0 1 x ≤ 0) ∧
    (∀ J, HasGap (kronCompl P P) 1 J) ∧
    (1 - p) * (1 - ‖(0 : ℂ)‖ ^ 2 * 1 ^ 2 + ‖(0 : ℂ)‖ ^ 2 * (1 + 0) ^ 2 + 0) ≤ 1 - p ∧
    ∀ z : ℂ, ‖z‖ = 2 →
      ‖gapY (kronCompl P P) 1 p z d
          - mainY (fMat (kronCompl P P) p 1 0 1) p 1 d
              (fun x => (gapY (kronCompl P P) 1 p z d x x).re)‖ ≤ 0 := by
  sorry

/-- Restoring the masks without the gap in one coefficient of (7): since `‖T_j‖ ≤ 1` for every mask, the
cost is at most the dimension of the traced index times `‖d‖_∞` times the probability that the gap (8)
fails. -/
theorem restore_off_gap (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : IsSymmProj P)
    (hQ : IsSymmProj Q) (g p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (d : N × N' → ℝ) (j : ℕ) :
    let T : Finset (N × N') → Matrix (N × N') (N × N') ℂ := fun J =>
      termT (kronC P Q) (kronCompl P Q) J j * cdiag d * (termT (kronC P Q) (kronCompl P Q) J j)ᴴ
    let bad : ℝ := bernE p fun J : Finset (N × N') =>
      if HasGap (kronCompl P Q) g J then (0 : ℝ) else 1
    ‖pTr₁ (bernE p T)‖ ≤ ‖pTr₁ (gapE (kronCompl P Q) g p T)‖ + Fintype.card N' * ‖d‖ * bad ∧
    ‖pTr₂ (bernE p T)‖ ≤ ‖pTr₂ (gapE (kronCompl P Q) g p T)‖ + Fintype.card N * ‖d‖ * bad := by
  intro T bad
  obtain ⟨hBs, hB⟩ := s_kron_proj P Q hP.1 hP.2 hQ.1 hQ.2
  have hBn : ‖kronC P Q‖ ≤ 1 := s_norm_proj_le _ hBs hB
  have hHn : ‖kronCompl P Q‖ ≤ 1 := by
    refine s_norm_proj_le _ ?_
      (IsIdempotentElem.one_sub (show IsIdempotentElem (kronC P Q) from hB))
    rw [kronCompl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    exact congrArg (fun X => 1 - X) hBs
  have hT : ∀ J, ‖T J‖ ≤ ‖d‖ := fun J => s_norm_term_le _ _ hBn hHn J j d
  have hsplit : bernE p T = gapE (kronCompl P Q) g p T
      + bernE p (fun J => if HasGap (kronCompl P Q) g J then 0 else T J) := by
    unfold gapE bernE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : HasGap (kronCompl P Q) g J <;> simp [h]
  have hrest : ‖bernE p (fun J => if HasGap (kronCompl P Q) g J then 0 else T J)‖
      ≤ ‖d‖ * bad := by
    simp only [bad, bernE, smul_eq_mul]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    have hw : 0 ≤ bernW p J :=
      mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    rw [norm_smul, Real.norm_of_nonneg hw, mul_left_comm ‖d‖]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases h : HasGap (kronCompl P Q) g J
    · simp [h]
    · simpa [h] using hT J
  have hadd₁ : ∀ X Y : Matrix (N × N') (N × N') ℂ, pTr₁ (X + Y) = pTr₁ X + pTr₁ Y := by
    intro X Y
    ext i i'
    simp [pTr₁, Finset.sum_add_distrib]
  have hadd₂ : ∀ X Y : Matrix (N × N') (N × N') ℂ, pTr₂ (X + Y) = pTr₂ X + pTr₂ Y := by
    intro X Y
    ext i i'
    simp [pTr₂, Finset.sum_add_distrib]
  constructor
  · rw [hsplit, hadd₁]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((pTr_norm_le _).1.trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _)
  · rw [hsplit, hadd₂]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((pTr_norm_le _).2.trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _)

end

end SICompletion

end
