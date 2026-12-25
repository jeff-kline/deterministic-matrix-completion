module

public import SICompletion.Scalars
public import SICompletion.Weighted

/-!
# Proposition 6, assuming (15)

The bound (7) with constants that do not depend on the dimension, on the condition that the second
formula of (15) holds with an operator-norm error at most `ε`. The formula (15) itself, which the paper
proves from the entry estimates of Lemma 7, is a hypothesis here. The bound also contains the probability
that the gap (8) fails, as an explicit term. That this probability is small is not proved here. In the
paper `ε = O(n^{-1-δ})`, so that `n ε = O(n^{-δ})`.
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
circle `‖z‖ = R` with operator-norm error at most `ε`. Then for every `j` the norms of both partial traces
of `E T_j D T_j*` are at most `C R^{-2j} (L(d) + n ε)`, with `n` the larger dimension, plus the cost
`n' ‖d‖_∞ P(gap fails)` of the masks without the gap, with `n'` the dimension of the traced index.

That the gap (8) fails with small probability is not proved here; the paper takes it from Blanchi's
theorem. The paper's conditions on the size of `d` enter only through `ε` and the last term. For given
data the hypothesis on (15) holds for some finite `ε`, since both sides are bounded on the circle; what
the paper's proof of (15) adds is that `n ε` tends to zero. -/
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
  obtain ⟨R', δ₀, K, hR', hδ₀, hbr⟩ := uniform_branch p q₀ q₁ hp hpq h01 hq
  have hp1 : p < 1 := by linarith
  have hK : 0 < K := by
    obtain ⟨r₀, hr1, hr2, -⟩ := hbr q₀ ⟨le_rfl, h01⟩
    have h : 0 < p / (q₀ * (1 - p)) := div_pos hp (mul_pos (by linarith) (by linarith))
    linarith
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = min R' (1 + g / 2) := ⟨_, rfl⟩
  have hR₀1 : 1 < R₀ := hR₀ ▸ lt_min hR' (by linarith)
  have hR₀R : R₀ ≤ R' := hR₀ ▸ min_le_left _ _
  have hR₀g : R₀ ≤ 1 + g / 2 := hR₀ ▸ min_le_right _ _
  have hRg₀ : R₀ * (1 - g) < 1 := by
    rcases le_or_gt g 1 with h | h
    · have h1 := mul_le_mul_of_nonneg_right hR₀g (sub_nonneg.2 h)
      nlinarith
    · have h1 := mul_neg_of_pos_of_neg (show 0 < R₀ by linarith) (show 1 - g < 0 by linarith)
      linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 3 * K ^ 2 + 6 * (K + K ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀ : ℝ, κ₀ = min 1 (δ₀ / (2 * M + 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ₀ := hκ ▸ lt_min one_pos (div_pos hδ₀ (by linarith))
  have hκ1 : κ₀ ≤ 1 := hκ ▸ min_le_left _ _
  have hκM : κ₀ * M ≤ δ₀ / 2 := by
    have h : κ₀ * (2 * M + 1) ≤ δ₀ :=
      (le_div_iff₀ (by linarith)).1 (hκ ▸ min_le_right _ _)
    nlinarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = p ^ 2 * K ^ 2 * (1 + K) ^ 2
      * (1 + (1 - p) * (max 0 (1 + 6 * (K + K ^ 2)) + K ^ 2 * 2 ^ 2) / (δ₀ / 2)) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = (1 - p) * (1 + K) ^ 2 / (δ₀ / 2) + 1 := ⟨_, rfl⟩
  refine ⟨R₀, κ₀, max C₁ C₂, hR₀1, hRg₀, hκ0, fun q hqI => ?_⟩
  obtain ⟨r₀, -, hrK, hr⟩ := hbr q hqI
  have hq0 : 0 ≤ q := by linarith [hqI.1]
  have hq1 : q ≤ 1 := by linarith [hqI.2]
  have hex : ∀ z : ℂ, ∃ w : ℂ, ‖z‖ ≤ R₀ → ‖w‖ ≤ r₀ ∧ BranchEq p q z w := by
    intro z
    by_cases hz : ‖z‖ ≤ R₀
    · obtain ⟨w, hw⟩ := (hr z (hz.trans hR₀R)).1.exists
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using hex
  have hfacts : ∀ z : ℂ, ‖z‖ ≤ R₀ →
      (1 - p) * (1 + ‖u z‖ ^ 2 * q * (1 - q)) ≤ 1 - δ₀ ∧
      δ₀ ≤ ‖1 - (1 - (q : ℂ)) * u z‖ ∧ δ₀ ≤ ‖branchEll p q (u z)‖ ∧
      ‖branchEll p q (u z)‖ ≤ K := by
    intro z hz
    have h := (hr z (hz.trans hR₀R)).2 (u z) (hu z hz).1 (hu z hz).2
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨u, fun z hz => ⟨(hu z hz).2, norm_pos_iff.1 (hδ₀.trans_le (hfacts z hz).2.1),
    fun w hw hne => ?_⟩, ?_⟩
  · by_contra hlt
    exact hne ((hr z (hz.trans hR₀R)).1.unique
      ⟨(not_lt.1 hlt).trans (hu z hz).1, hw⟩ (hu z hz))
  intro R hR1 hRR N N' _ _ _ _ P Q hP hQ hPd hQd d hd ε h15 j
  have hR : 0 < R := by linarith
  have hRg : R * (1 - g) < 1 := by
    rcases le_or_gt g 1 with h | h
    · exact (mul_le_mul_of_nonneg_right hRR (sub_nonneg.2 h)).trans_lt hRg₀
    · have h1 := mul_neg_of_pos_of_neg hR (show 1 - g < 0 by linarith)
      linarith
  have hz : ∀ z : ℂ, ‖z‖ = R → ‖z‖ ≤ R₀ := fun z h => h.le.trans hRR
  have huK : ∀ z : ℂ, ‖z‖ = R → ‖u z‖ ≤ K := fun z h => (hu z (hz z h)).1.trans hrK
  have hs0 : 0 ≤ √q := Real.sqrt_nonneg _
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.2 hq1
  have hs2 : √q ^ 2 = q := Real.sq_sqrt hq0
  have hκ' : ∀ z : ℂ, ‖z‖ = R → ∀ x, kerD P Q (u z) q x ≤ 6 * (K + K ^ 2) * κ₀ := by
    intro z h x
    have h1 : |(u z).re + ‖u z‖ ^ 2 * q| ≤ K + K ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans (huK z h)) ?_)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hq0)]
      exact (mul_le_of_le_one_right (sq_nonneg _) hq1).trans
        (pow_le_pow_left₀ (norm_nonneg _) (huK z h) 2)
    have h2 : |P x.1 x.1 * Q x.2 x.2 - q| ≤ 3 * κ₀ := by
      have ha := hPd x.1
      have hb := hQd x.2
      have e : P x.1 x.1 * Q x.2 x.2 - q
          = √q * (P x.1 x.1 - √q) + √q * (Q x.2 x.2 - √q)
            + (P x.1 x.1 - √q) * (Q x.2 x.2 - √q) := by
        linear_combination hs2
      have h3 : ∀ a : ℝ, |a| ≤ κ₀ → |√q * a| ≤ κ₀ := fun a h => by
        rw [abs_mul, abs_of_nonneg hs0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h
      have h4 : |(P x.1 x.1 - √q) * (Q x.2 x.2 - √q)| ≤ κ₀ := by
        rw [abs_mul]
        exact (mul_le_mul ha hb (abs_nonneg _) hκ0.le).trans (mul_le_of_le_one_left hκ0.le hκ1)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h5 := (abs_add_le (√q * (P x.1 x.1 - √q)) (√q * (Q x.2 x.2 - √q))).trans
        (add_le_add (h3 _ ha) (h3 _ hb))
      linarith
    refine (le_abs_self _).trans ?_
    rw [kerD, abs_mul, abs_mul, abs_neg, abs_two]
    have h6 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    linarith
  have hcontr : ∀ z : ℂ, ‖z‖ = R → (1 - p) * (1 - ‖u z‖ ^ 2 * q ^ 2
      + ‖u z‖ ^ 2 * (√q + κ₀) ^ 2 + 6 * (K + K ^ 2) * κ₀) ≤ 1 - δ₀ / 2 := by
    intro z h
    have h1 := (hfacts z (hz z h)).1
    have h2 : ‖u z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (huK z h) 2
    have h3 : 2 * √q * κ₀ + κ₀ ^ 2 ≤ 3 * κ₀ := by
      have h31 := mul_le_mul_of_nonneg_right hs1 hκ0.le
      have h32 := mul_le_mul_of_nonneg_right hκ1 hκ0.le
      nlinarith
    have h4 : ‖u z‖ ^ 2 * (2 * √q * κ₀ + κ₀ ^ 2) ≤ K ^ 2 * (3 * κ₀) :=
      mul_le_mul h2 h3 (by positivity) (sq_nonneg _)
    have e : 1 - ‖u z‖ ^ 2 * q ^ 2 + ‖u z‖ ^ 2 * (√q + κ₀) ^ 2 + 6 * (K + K ^ 2) * κ₀
        = (1 + ‖u z‖ ^ 2 * q * (1 - q))
          + (‖u z‖ ^ 2 * (2 * √q * κ₀ + κ₀ ^ 2) + 6 * (K + K ^ 2) * κ₀) := by
      linear_combination (‖u z‖ ^ 2) * hs2
    have h5 : (1 - p) * (‖u z‖ ^ 2 * (2 * √q * κ₀ + κ₀ ^ 2) + 6 * (K + K ^ 2) * κ₀)
        ≤ ‖u z‖ ^ 2 * (2 * √q * κ₀ + κ₀ ^ 2) + 6 * (K + K ^ 2) * κ₀ :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have h6 : κ₀ * M = K ^ 2 * (3 * κ₀) + 6 * (K + K ^ 2) * κ₀ := by
      rw [hM]
      ring
    rw [e, mul_add]
    linarith
  have h := prop6_of_approx P Q hP hQ (√q) κ₀ (6 * (K + K ^ 2) * κ₀) q p g R K (δ₀ / 2) ε
    (fun z => branchEll p q (u z)) u hPd hQd hp hp1.le hR hRg (by linarith)
    (fun z h => norm_pos_iff.1 (hδ₀.trans_le (hfacts z (hz z h)).2.2.1))
    (fun z h => (hfacts z (hz z h)).2.2.2) huK hκ' hcontr d hd h15 j
  have hε : 0 ≤ ε :=
    (norm_nonneg _).trans (h15 (R : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]))
  have hq' : |1 - q| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hq'' : 1 + K * |1 - q| ≤ 1 + K := add_le_add le_rfl (mul_le_of_le_one_right hK.le hq')
  have hsq : (1 + K * |1 - q|) ^ 2 ≤ (1 + K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq'' 2
  have h1p : 0 ≤ 1 - p := by linarith
  have hb1 : prop6C₁ p K q (√q) κ₀ (6 * (K + K ^ 2) * κ₀) (δ₀ / 2) ≤ C₁ := by
    have hk : 6 * (K + K ^ 2) * κ₀ ≤ 6 * (K + K ^ 2) :=
      mul_le_of_le_one_right (by positivity) hκ1
    have hs : (√q + κ₀) ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hs0 hκ0.le) (by linarith) 2
    rw [prop6C₁, hC₁]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
      (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (max_le_max le_rfl (add_le_add le_rfl hk))
          (mul_le_mul_of_nonneg_left hs (sq_nonneg _))) h1p) (by linarith))) ?_ (by positivity)
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg h1p
      (add_nonneg (le_max_left _ _) (by positivity))) (by linarith))
  have hb2 : prop6C₂ p K q (δ₀ / 2) ≤ C₂ := by
    rw [prop6C₂, hC₂]
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h1p)
      (by linarith)) le_rfl
  have hLd : 0 ≤ lineSum d := b_lineSum_nonneg d
  have hnε : 0 ≤ max (Fintype.card N : ℝ) (Fintype.card N') * ε :=
    mul_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) hε
  have hfin : ∀ t : ℝ, R ^ (2 * j) * t
        ≤ prop6C₁ p K q (√q) κ₀ (6 * (K + K ^ 2) * κ₀) (δ₀ / 2) * lineSum d
          + prop6C₂ p K q (δ₀ / 2) * (max (Fintype.card N : ℝ) (Fintype.card N') * ε) →
      t ≤ max C₁ C₂ * (R ^ (2 * j))⁻¹
        * (lineSum d + max (Fintype.card N : ℝ) (Fintype.card N') * ε) := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_right (hb1.trans (le_max_left C₁ C₂)) hLd
    have h2 := mul_le_mul_of_nonneg_right (hb2.trans (le_max_right C₁ C₂)) hnε
    have h3 : t ≤ max C₁ C₂ * (lineSum d + max (Fintype.card N : ℝ) (Fintype.card N') * ε)
        / R ^ (2 * j) := by
      rw [le_div_iff₀ (pow_pos hR _), mul_comm t, mul_add]
      linarith
    exact h3.trans_eq (by ring)
  have hres := restore_off_gap P Q hP hQ g p hp.le hp1.le d j
  exact ⟨hres.1.trans (add_le_add (hfin _ h.1) le_rfl),
    hres.2.trans (add_le_add (hfin _ h.2) le_rfl)⟩

end

end SICompletion

end
