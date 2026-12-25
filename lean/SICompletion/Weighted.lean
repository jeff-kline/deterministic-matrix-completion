module

public import SICompletion.BitAverage
public import SICompletion.LineSumLemmas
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
  -- the frozen statement keeps the `Fintype` instances of the section
  have _ := Fintype.card N + Fintype.card N'
  by_cases hxy : x = y
  · obtain rfl := hxy
    have h : (1 + u • (kronCompl P Q - (1 - (q : ℂ)) • (1 : Matrix (N × N') (N × N') ℂ))) x x
        = 1 - u * ((P x.1 x.1 * Q x.2 x.2 - q : ℝ) : ℂ) := by
      simp only [kronCompl, kronC, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, smul_eq_mul]
      push_cast
      ring
    rw [h, kerD]
    simp only [↓reduceIte, mul_one, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.one_im, Complex.mul_im]
    ring
  · have h : (1 + u • (kronCompl P Q - (1 - (q : ℂ)) • (1 : Matrix (N × N') (N × N') ℂ))) x y
        = -(u * ((P x.1 y.1 * Q x.2 y.2 : ℝ) : ℂ)) := by
      simp only [kronCompl, kronC, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxy, smul_eq_mul]
      push_cast
      ring
    rw [h, norm_neg, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hxy, ↓reduceIte, mul_zero, zero_add, add_zero]
    ring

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
  have hS : 0 ≤ S := (b_lineSum_nonneg src).trans hsrc
  have hε : 0 ≤ ε := (b_lineSum_nonneg e).trans he
  have habs : ∀ x, |y x| = y x := fun x => abs_of_nonneg (hy x)
  rcases isEmpty_or_nonempty N with hN | hN
  · rw [b_lineSum_of_isEmpty_left y]
    linarith
  rcases isEmpty_or_nonempty N' with hN' | hN'
  · rw [b_lineSum_of_isEmpty_right y]
    linarith
  rcases b_lineSum_attained y with ⟨i, hi⟩ | ⟨j, hj⟩
  · simp only [habs] at hi
    have hrow : ∀ i', ∑ j', y (i', j') ≤ lineSum y := fun i' => by
      simpa only [habs] using b_row_le_lineSum y i'
    refine b_line_le (fun j => (i, j)) y src e D₀
      (fun j => ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * y x') q w p S ε κ' _ _
      hD hp hy ?_ ?_ ?_ hi (fun j => heq (i, j))
    · exact (b_row_le_lineSum src i).trans hsrc
    · exact (b_row_le_lineSum e i).trans he
    · exact b_kernel_row P Q hP.1 hP.2 hQ.1 hQ.2 s κ hPd hQd y hy _ hrow i
  · simp only [habs] at hj
    have hcol : ∀ j', ∑ i', y (i', j') ≤ lineSum y := fun j' => by
      simpa only [habs] using b_col_le_lineSum y j'
    refine b_line_le (fun i => (i, j)) y src e D₀
      (fun i => ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * y x') q w p S ε κ' _ _
      hD hp hy ?_ ?_ ?_ hj (fun i => heq (i, j))
    · exact (b_col_le_lineSum src j).trans hsrc
    · exact (b_col_le_lineSum e j).trans he
    · exact b_kernel_col P Q hP.1 hP.2 hQ.1 hQ.2 s κ hPd hQd y hy _ hcol j

/-- The bound for `L(y)` in the proof of Proposition 6:
`(p² |ℓ|² A L(d) + n ε) / δ`, with `A = max(0, 1 - |u|² q² + κ') + |u|² (s+κ)²`. -/
def lineBound (p : ℝ) (ℓ u : ℂ) (q s κ κ' δ ε Ld n : ℝ) : ℝ :=
  (p ^ 2 * ‖ℓ‖ ^ 2 * (max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') + ‖u‖ ^ 2 * (s + κ) ^ 2) * Ld + n * ε) / δ

section

omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem b_kronC_eq (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) :
    kronC P Q = P.map Complex.ofReal ⊗ₖ Q.map Complex.ofReal := by
  ext x y
  simp [kronC]

omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem b_kronC_conjTranspose (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : Pᵀ = P)
    (hQ : Qᵀ = Q) : (kronC P Q)ᴴ = kronC P Q := by
  rw [b_kronC_eq, conjTranspose_kronecker, b_map_conjTranspose P hP, b_map_conjTranspose Q hQ]

omit [DecidableEq N] [DecidableEq N'] in
theorem b_kronC_mul_self (P : Matrix N N ℝ) (Q : Matrix N' N' ℝ) (hP : P * P = P)
    (hQ : Q * Q = Q) : kronC P Q * kronC P Q = kronC P Q := by
  rw [b_kronC_eq, ← mul_kronecker_mul, b_map_mul_self P hP, b_map_mul_self Q hQ]

end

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
  set k : N × N' → N × N' → ℝ := fun x x' =>
    ‖(1 + u • (kronCompl P Q - (1 - (q : ℂ)) • (1 : Matrix (N × N') (N × N') ℂ))) x x'‖ ^ 2
    with hk
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = p ^ 2 * ‖ℓ‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - p) / (p ^ 2 * ‖ℓ‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = (p : ℂ) * ℓ * (1 - (1 - (q : ℂ)) * u) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = max (Fintype.card N : ℝ) (Fintype.card N') := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') + ‖u‖ ^ 2 * (s + κ) ^ 2 :=
    ⟨_, rfl⟩
  have hℓ' : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  have hP0 : 0 < p ^ 2 * ‖ℓ‖ ^ 2 := by positivity
  have ha0 : 0 < a := ha ▸ hP0
  have hc0 : 0 ≤ c := hc ▸ div_nonneg (sub_nonneg.2 hp1) hP0.le
  have hca : c * a = 1 - p := by rw [hc, ha, div_mul_cancel₀ _ hP0.ne']
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hErr
  have hA0 : 0 ≤ A := hA ▸ add_nonneg (le_max_left _ _) (by positivity)
  have hn0 : 0 ≤ n := hn ▸ le_max_of_le_left (Nat.cast_nonneg _)
  have habs : ∀ x, |y x| = y x := fun x => abs_of_nonneg (hy x)
  have hk0 : ∀ x x', 0 ≤ k x x' := fun x x' => sq_nonneg _
  -- the kernel applied to a vector
  have hker : ∀ (v : N × N' → ℝ) (x : N × N'), ∑ x', k x x' * v x'
      = (1 - ‖u‖ ^ 2 * q ^ 2) * v x
        + ‖u‖ ^ 2 * (∑ x' : N × N', (P x.1 x'.1) ^ 2 * (Q x.2 x'.2) ^ 2 * v x')
        + kerD P Q u q x * v x := by
    intro v x
    have h : ∀ x', k x x' * v x' = (1 - ‖u‖ ^ 2 * q ^ 2) * (if x = x' then v x' else 0)
        + ‖u‖ ^ 2 * ((P x.1 x'.1) ^ 2 * (Q x.2 x'.2) ^ 2 * v x')
        + kerD P Q u q x * (if x = x' then v x' else 0) := by
      intro x'
      simp only [hk]
      rw [kernel_sq]
      split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  -- the diagonal of the second formula of (15)
  have hf : ∀ x x', ‖fMat (kronCompl P Q) p ℓ u q x x'‖ ^ 2 = a * k x x' := by
    intro x x'
    simp only [fMat, Matrix.smul_apply, smul_eq_mul, hk, ha]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    ring
  have hsw : ∀ (v : N × N' → ℝ) (x : N × N'),
      (fMat (kronCompl P Q) p ℓ u q * cdiag v * (fMat (kronCompl P Q) p ℓ u q)ᴴ) x x
        = ((a * ∑ x', k x x' * v x' : ℝ) : ℂ) := by
    intro v x
    rw [cdiag, b_sandwich_diag, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x' _ => by rw [hf, mul_assoc]
  have heq : ∀ x, y x = a * (∑ x', k x x' * d x')
      + (1 - p) * ((1 - ‖u‖ ^ 2 * q ^ 2) * y x
        + ‖u‖ ^ 2 * (∑ x' : N × N', (P x.1 x'.1) ^ 2 * (Q x.2 x'.2) ^ 2 * y x')
        + kerD P Q u q x * y x) + (Err x x).re := by
    intro x
    have h := congrArg Complex.re (hdiag x)
    rw [hY, Matrix.add_apply, mainY, Matrix.add_apply, Matrix.smul_apply, hsw, hsw,
      smul_eq_mul, ← hc, ← Complex.ofReal_mul, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, ← mul_assoc c, hca,
      hker y] at h
    exact h.symm
  -- the source term
  have hsrc : lineSum (fun x => a * ∑ x', k x x' * d x') ≤ a * A * lineSum d := by
    have hLd := b_lineSum_nonneg d
    have h1 : ∀ x, |a * ∑ x', k x x' * d x'| ≤ a * (max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') * |d x|
        + ‖u‖ ^ 2 * (∑ x' : N × N', (P x.1 x'.1) ^ 2 * (Q x.2 x'.2) ^ 2 * |d x'|)) := by
      intro x
      rw [abs_mul, abs_of_pos ha0]
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (hk0 _ _)]
      rw [hker (fun x' => |d x'|) x]
      have h2 : (1 - ‖u‖ ^ 2 * q ^ 2 + kerD P Q u q x) * |d x|
          ≤ max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') * |d x| :=
        mul_le_mul_of_nonneg_right (le_max_of_le_right (by linarith [hκ' x])) (abs_nonneg _)
      linarith
    have h3 : ∀ X D K : ℝ,
        X ≤ a * (max 0 (1 - ‖u‖ ^ 2 * q ^ 2 + κ') * D + ‖u‖ ^ 2 * K) → D ≤ lineSum d →
        K ≤ (s + κ) ^ 2 * lineSum d → X ≤ a * A * lineSum d := by
      intro X D K hX hD hK
      refine hX.trans ?_
      rw [mul_assoc a, hA, add_mul, mul_assoc (‖u‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hD (le_max_left _ _))
        (mul_le_mul_of_nonneg_left hK (sq_nonneg _))) ha0.le
    refine b_lineSum_le _ _ (mul_nonneg (mul_nonneg ha0.le hA0) hLd) (fun i => ?_) (fun j => ?_)
    · refine h3 _ (∑ j, |d (i, j)|)
        (∑ j, ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * |d x'|)
        ((Finset.sum_le_sum fun j _ => h1 (i, j)).trans_eq ?_) (b_row_le_lineSum d i)
        (b_kernel_row P Q hP.1 hP.2 hQ.1 hQ.2 s κ hPd hQd (fun x => |d x|)
          (fun _ => abs_nonneg _) _ (fun i' => b_row_le_lineSum d i') i)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · refine h3 _ (∑ i, |d (i, j)|)
        (∑ i, ∑ x' : N × N', (P i x'.1) ^ 2 * (Q j x'.2) ^ 2 * |d x'|)
        ((Finset.sum_le_sum fun i _ => h1 (i, j)).trans_eq ?_) (b_col_le_lineSum d j)
        (b_kernel_col P Q hP.1 hP.2 hQ.1 hQ.2 s κ hPd hQd (fun x => |d x|)
          (fun _ => abs_nonneg _) _ (fun j' => b_col_le_lineSum d j') j)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- the error term
  have herr : lineSum (fun x => (Err x x).re) ≤ n * ε := by
    have h1 : ∀ x, |(Err x x).re| ≤ ε := fun x =>
      (Complex.abs_re_le_norm _).trans ((b_norm_diag_entry_le Err x).trans hErr)
    refine b_lineSum_le _ _ (mul_nonneg hn0 hε0) (fun i => ?_) (fun j => ?_)
    · refine (Finset.sum_le_sum fun j _ => h1 (i, j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hn]; exact le_max_right _ _) hε0
    · refine (Finset.sum_le_sum fun i _ => h1 (i, j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hn]; exact le_max_left _ _) hε0
  have hL : lineSum y ≤ lineBound p ℓ u q s κ κ' δ ε (lineSum d) n := by
    have h := lineSum_contraction P Q hP hQ s κ κ' q ‖u‖ p _ _ hPd hQd (kerD P Q u q) _ _ y
      hκ' hp1 hy hsrc herr heq
    have h2 := mul_le_mul_of_nonneg_right hcontr (b_lineSum_nonneg y)
    rw [lineBound, ← ha, ← hA, le_div_iff₀ hδ]
    linarith
  rw [← hα, ← hc, ← hn]
  refine ⟨hL, ?_⟩
  -- the partial traces
  have hBs : (kronC P Q)ᴴ = kronC P Q := b_kronC_conjTranspose P Q hP.1 hQ.1
  have hBB : kronC P Q * kronC P Q = kronC P Q := b_kronC_mul_self P Q hP.2 hQ.2
  have hBn : ‖kronC P Q‖ ≤ 1 := b_norm_proj_le _ hBs hBB
  have hBH : kronC P Q * kronCompl P Q = 0 := by
    rw [kronCompl, Matrix.mul_sub, Matrix.mul_one, hBB, sub_self]
  have hBf : kronC P Q * fMat (kronCompl P Q) p ℓ u q = α • kronC P Q := by
    have h : kronC P Q * (1 + u • (kronCompl P Q
        - (1 - (q : ℂ)) • (1 : Matrix (N × N') (N × N') ℂ)))
        = (1 - (1 - (q : ℂ)) * u) • kronC P Q := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, hBH, Matrix.mul_smul,
        Matrix.mul_one]
      module
    rw [fMat, Matrix.mul_smul, h, smul_smul, hα]
  have hfB : (fMat (kronCompl P Q) p ℓ u q)ᴴ * kronC P Q = star α • kronC P Q := by
    have h := congrArg conjTranspose hBf
    rwa [conjTranspose_mul, conjTranspose_smul, hBs] at h
  have hsand : ∀ D : Matrix (N × N') (N × N') ℂ,
      kronC P Q * (fMat (kronCompl P Q) p ℓ u q * D * (fMat (kronCompl P Q) p ℓ u q)ᴴ)
          * kronC P Q
        = ((‖α‖ ^ 2 : ℝ) : ℂ) • (kronC P Q * D * kronC P Q) := by
    intro D
    have h : kronC P Q * (fMat (kronCompl P Q) p ℓ u q * D * (fMat (kronCompl P Q) p ℓ u q)ᴴ)
          * kronC P Q
        = (kronC P Q * fMat (kronCompl P Q) p ℓ u q) * D
            * ((fMat (kronCompl P Q) p ℓ u q)ᴴ * kronC P Q) := by
      simp only [Matrix.mul_assoc]
    have hz : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' α
    rw [h, hBf, hfB, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz]
  have hZ : kronC P Q * Ybar * kronC P Q
      = ((‖α‖ ^ 2 : ℝ) : ℂ) • (kronC P Q * cdiag d * kronC P Q
          + (c : ℂ) • (kronC P Q * cdiag y * kronC P Q))
        + kronC P Q * Err * kronC P Q := by
    rw [hY, mainY, ← hc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsand, hsand, smul_add, smul_comm (c : ℂ)]
  have hBEB : ‖kronC P Q * Err * kronC P Q‖ ≤ ε := by
    calc ‖kronC P Q * Err * kronC P Q‖ ≤ ‖kronC P Q * Err‖ * ‖kronC P Q‖ := l2_opNorm_mul _ _
      _ ≤ ‖kronC P Q‖ * ‖Err‖ * ‖kronC P Q‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 1 * ε * 1 := by gcongr
      _ = ε := by ring
  have hcomp : ∀ v : N × N' → ℝ,
      ‖pTr₁ (kronC P Q * cdiag v * kronC P Q)‖ ≤ lineSum v ∧
      ‖pTr₂ (kronC P Q * cdiag v * kronC P Q)‖ ≤ lineSum v := by
    intro v
    rw [b_kronC_eq]
    exact pTr_compress_diagonal_norm_le _ _ (b_map_conjTranspose P hP.1)
      (b_map_mul_self P hP.2) (b_map_conjTranspose Q hQ.1) (b_map_mul_self Q hQ.2) v
  constructor
  · rw [hZ, b_pTr₁_add, b_pTr₁_smul, b_pTr₁_add, b_pTr₁_smul]
    refine b_norm_combo _ _ _ _ _ _ _ _ (sq_nonneg _) hc0 (hcomp d).1 ((hcomp y).1.trans hL) ?_
    exact (pTr_norm_le _).1.trans (mul_le_mul_of_nonneg_left hBEB (Nat.cast_nonneg _))
  · rw [hZ, b_pTr₂_add, b_pTr₂_smul, b_pTr₂_add, b_pTr₂_smul]
    refine b_norm_combo _ _ _ _ _ _ _ _ (sq_nonneg _) hc0 (hcomp d).2 ((hcomp y).2.trans hL) ?_
    exact (pTr_norm_le _).2.trans (mul_le_mul_of_nonneg_left hBEB (Nat.cast_nonneg _))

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
  have hs : halfProjᵀ = halfProj := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [halfProj]
  have hm : halfProj * halfProj = halfProj := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [halfProj, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ∀ i, halfProj i i = 1 / 2 := by
    intro i
    fin_cases i <;> simp [halfProj]
  have he : ∀ i j, halfProj i j = 1 / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [halfProj]
  have hu : ‖(4 / 7 : ℂ)‖ = 4 / 7 := by
    rw [norm_div]
    norm_num
  have hD : ∀ x, kerD halfProj halfProj (4 / 7) (1 / 4) x = 0 := by
    intro x
    rw [kerD, hd, hd]
    ring
  refine ⟨⟨hs, hm⟩, fun i => by rw [hd]; simp, fun x => (hD x).le, by rw [hu]; norm_num,
    fun x => ?_⟩
  have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
  have hsum : ∀ v : ℝ, (fMat (kronCompl halfProj halfProj) (1 / 8) 7 (4 / 7) (1 / 4)
        * cdiag (fun _ : Fin 2 × Fin 2 => v)
        * (fMat (kronCompl halfProj halfProj) (1 / 8) 7 (4 / 7) (1 / 4))ᴴ
        : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x x
      = (((7 / 8) ^ 2 * (52 / 49) * v : ℝ) : ℂ) := by
    intro v
    rw [cdiag, b_sandwich_diag]
    have hf : ∀ x', ‖fMat (kronCompl halfProj halfProj) (1 / 8) 7 (4 / 7) (1 / 4) x x'‖ ^ 2
        = (7 / 8) ^ 2 * ((48 / 49) * (if x = x' then 1 else 0) + 1 / 49) := by
      intro x'
      have h := kernel_sq halfProj halfProj (4 / 7) (1 / 4) x x'
      rw [hD, hu, he, he] at h
      rw [fMat, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, h, norm_mul,
        Complex.norm_real, h7, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      ring
    congr 1
    simp only [hf, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [mainY, Matrix.add_apply, Matrix.smul_apply, hsum, hsum, smul_eq_mul, h7,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  norm_num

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
