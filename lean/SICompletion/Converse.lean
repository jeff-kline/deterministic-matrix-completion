module

public import SICompletion.Certificate
public import SICompletion.ConverseLemmas

/-!
# The deterministic step of the converse half of Theorem 1 (Section 5)

A contraction `W` with `⟨W, X⟩ = ∑ σ_k` (by duality, a subgradient of the nuclear norm at
`X = U diag(σ) Vᵀ`, `σ` positive) is `S + D` with `D` a normal contraction. The reverse inclusion is in the
imported library. Consequently `X` is a minimizer of the completion program exactly when `C ≤ 1`, and it is
not a minimizer when `C > 1`. That `C > 1` with probability tending to one below the threshold is not
formalized. The statements at the end treat one singular frame in dimension two: `C` can be on either side
of one, and with the cell `(0, 0)` erased the hypotheses of the recovery statement hold.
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
  have h2 : ∃ Z : Matrix N N ℝ, IsCertificate U V E Z ∧ opNorm Z < 2 := by
    rw [← certNorm_lt_iff]
    refine lt_of_le_of_lt hC ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr one_lt_two
  obtain ⟨Z₁, hZ₁, hZ₁2⟩ := h2
  have hK : IsCompact {Z : Matrix N N ℝ | IsCertificate U V E Z ∧ opNorm Z ≤ 2} :=
    (a_isCompact_ball 2).of_isClosed_subset
      ((a_isClosed_cert U V E).inter (isClosed_le a_continuous_opNorm continuous_const))
      fun Z hZ => hZ.2
  obtain ⟨Z₀, h0, hmin⟩ := hK.exists_isMinOn ⟨Z₁, hZ₁, hZ₁2.le⟩ a_continuous_opNorm.continuousOn
  refine ⟨Z₀, h0.1, ?_⟩
  by_contra h
  have h1 : 1 < opNorm Z₀ := not_le.mp h
  have hlt : certNorm U V E < ENNReal.ofReal (opNorm Z₀) := by
    refine lt_of_le_of_lt hC ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (one_pos.trans h1)).mpr h1
  obtain ⟨Z₂, hZ₂, h3⟩ := (certNorm_lt_iff U V E _).mp hlt
  have h4 : opNorm Z₀ ≤ opNorm Z₂ := isMinOn_iff.mp hmin Z₂ ⟨hZ₂, h3.le.trans h0.2⟩
  linarith

section Frames

variable [DecidableEq K]

/-- The structure of the subgradients of the nuclear norm at `X` (Section 5): a contraction `W` with
`⟨W, X⟩ = ∑ σ_k` is `S` plus a normal contraction. -/
theorem subgradient_structure (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 < σ k) (W : Matrix N N ℝ) (hW : opNorm W ≤ 1)
    (hpair : frobInner W (lowRank U V σ) = ∑ k, σ k) :
    normalProj U V (W - polarFactor U V) = W - polarFactor U V ∧
      opNorm (W - polarFactor U V) ≤ 1 := by
  have hsum : ∑ k, (Vᵀ * (Wᵀ * U)) k k * σ k = ∑ k, σ k := by
    rw [← a_pair]
    exact hpair
  have h1 : ∀ k, (Vᵀ * (Wᵀ * U)) k k = 1 := by
    intro k
    have hle : ∀ j ∈ Finset.univ, (Vᵀ * (Wᵀ * U)) j j * σ j ≤ σ j := fun j _ =>
      mul_le_of_le_one_left (hσ j).le (a_col U V hU hV W hW j).1
    have h := (Finset.sum_eq_sum_iff_of_le hle).mp hsum k (Finset.mem_univ k)
    exact mul_right_cancel₀ (hσ k).ne' (h.trans (one_mul _).symm)
  have hWV : W * V = U := by
    ext i k
    exact (a_col U V hU hV W hW k).2 (h1 k) i
  have hWT : opNorm Wᵀ ≤ 1 := (a_opNorm_transpose W).le.trans hW
  have hWU : Wᵀ * U = V := by
    ext i k
    refine (a_col V U hV hU Wᵀ hWT k).2 ?_ i
    rw [transpose_transpose, show Uᵀ * (W * V) = (Vᵀ * (Wᵀ * U))ᵀ by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc], transpose_apply]
    exact h1 k
  have hUW : Uᵀ * W = Vᵀ := by
    have h := congrArg Matrix.transpose hWU
    rwa [transpose_mul, transpose_transpose] at h
  have hDV : (W - polarFactor U V) * V = 0 := by
    unfold polarFactor
    rw [Matrix.sub_mul, hWV, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  have hUD : Uᵀ * (W - polarFactor U V) = 0 := by
    unfold polarFactor
    rw [Matrix.mul_sub, hUW, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hB : normalProj U V (W - polarFactor U V) = W - polarFactor U V := by
    generalize W - polarFactor U V = D at hDV hUD ⊢
    unfold normalProj
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U, hUD, Matrix.mul_zero, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hDV, Matrix.zero_mul, sub_zero]
  refine ⟨hB, ?_⟩
  have hS : (1 - U * Uᵀ) * polarFactor U V = 0 := by
    unfold polarFactor
    rw [← Matrix.mul_assoc, gr_proj_mul U hU, Matrix.zero_mul]
  rw [← hB]
  unfold normalProj
  rw [Matrix.mul_sub (1 - U * Uᵀ), hS, sub_zero]
  refine gr_opNorm_le_one _ (fun v => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact ((a_proj_dot U hU _).trans (gr_dot_le W hW _)).trans (a_proj_dot V hV v)

/-- `X` is a minimizer of the completion program exactly when `C ≤ 1`. No gap is assumed. This is slightly
stronger than Section 5, which shows that `X` is not a minimizer when `C > 1`, and is the unique one when
`C < 1` and the gap holds. -/
theorem minimizer_iff_certNorm_le_one (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k) (E : Set (N × N)) :
    IsCompletionMinimizer (lowRank U V σ) E ↔ certNorm U V E ≤ 1 := by
  constructor
  swap
  · intro hC Y hY
    obtain ⟨Z, hZ, hZ1⟩ := exists_certificate_of_certNorm_le_one U V E hC
    have hgap : ErasureGap U V E 0 := by
      intro H _
      have e : frobInner H (normalProj U V H) = frobNorm (normalProj U V H) ^ 2 := by
        rw [← gr_frobInner_self, gr_frobInner_proj, gr_normalProj_idem U V hU hV]
      rw [zero_mul, e]
      positivity
    have h := nucNorm_growth U V σ hU hV (fun k => (hσ k).le) E Z hZ hZ1 0 hgap _ hY
    rw [Real.sqrt_zero, mul_zero, zero_mul, add_sub_cancel] at h
    linarith
  intro hmin
  have hnuc := nucNorm_lowRank U V σ hU hV (fun k => (hσ k).le)
  have hS1 : opNorm (polarFactor U V) ≤ 1 := by
    have h := opNorm_polarFactor_add_le U V hU hV 0 (by rw [gr_opNorm_zero]; exact zero_le_one)
      (by simp [normalProj])
    rwa [add_zero] at h
  have hSK : opNorm (polarFactor U V) ≤ 1 ∧
      frobInner (polarFactor U V) (lowRank U V σ) = ∑ k, σ k :=
    ⟨hS1, gr_frobInner_polar_lowRank U V σ hU hV⟩
  have hK : IsCompact {W : Matrix N N ℝ | opNorm W ≤ 1 ∧
      frobInner W (lowRank U V σ) = ∑ k, σ k} :=
    (a_isCompact_ball 1).of_isClosed_subset
      ((isClosed_le a_continuous_opNorm continuous_const).inter
        (isClosed_eq (a_continuous_inner _) continuous_const))
      fun W hW => hW.1
  have hf : Continuous (fun W : Matrix N N ℝ => frobInner (a_restrict E W) (a_restrict E W)) :=
    (((a_continuous_restrict E).matrix_transpose).matrix_mul (a_continuous_restrict E)).matrix_trace
  obtain ⟨W₀, hW₀, hW₀min⟩ := hK.exists_isMinOn ⟨_, hSK⟩ hf.continuousOn
  set w := a_restrict E W₀ with hw
  -- the first-order condition at the point `W₀`, whose restriction to `E` has the smallest norm
  have step1 : ∀ W : Matrix N N ℝ, opNorm W ≤ 1 → frobInner W (lowRank U V σ) = ∑ k, σ k →
      frobInner w w ≤ frobInner W w := by
    intro W hW1 hW2
    set d := a_restrict E W - w with hd
    have hdd : 0 ≤ frobInner d d := by
      rw [gr_frobInner_self]
      positivity
    have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2 * frobInner w d + s * frobInner d d := by
      intro s hs0 hs1
      have hmem : opNorm (W₀ + s • (W - W₀)) ≤ 1 ∧
          frobInner (W₀ + s • (W - W₀)) (lowRank U V σ) = ∑ k, σ k := by
        refine ⟨a_opNorm_segment W₀ W hW₀.1 hW1 s hs0.le hs1, ?_⟩
        rw [a_inner_comm, gr_frobInner_add_right, a_inner_smul_right, a_inner_sub_right,
          a_inner_comm _ W₀, a_inner_comm _ W, hW₀.2, hW2, sub_self, mul_zero, add_zero]
      have h : frobInner w w ≤ frobInner (a_restrict E (W₀ + s • (W - W₀)))
          (a_restrict E (W₀ + s • (W - W₀))) := isMinOn_iff.mp hW₀min _ hmem
      rw [a_restrict_segment, ← hw, ← hd] at h
      have e : frobInner (w + s • d) (w + s • d)
          = frobInner w w + s * (2 * frobInner w d + s * frobInner d d) := by
        rw [gr_frobInner_add_left, gr_frobInner_add_right, gr_frobInner_add_right,
          a_inner_smul_left, a_inner_smul_left, a_inner_smul_right, a_inner_smul_right,
          a_inner_comm d w]
        ring
      rw [e] at h
      exact nonneg_of_mul_nonneg_right (by linarith) hs0
    have hwd : 0 ≤ frobInner w d := by
      by_contra hneg
      have hc : frobInner w d < 0 := not_le.mp hneg
      have hD : 0 < frobInner d d + 1 := by linarith
      set s := min 1 (-frobInner w d / (frobInner d d + 1)) with hs
      have hs0 : 0 < s := lt_min one_pos (div_pos (neg_pos.mpr hc) hD)
      have hsD : s * (frobInner d d + 1) ≤ -frobInner w d :=
        (le_div_iff₀ hD).mp (min_le_right _ _)
      have h := key s hs0 (min_le_left _ _)
      nlinarith
    have e : frobInner W w = frobInner w w + frobInner w d := by
      rw [hw, a_inner_restrict, ← hw, show a_restrict E W = w + d by rw [hd]; abel,
        gr_frobInner_add_left, a_inner_comm d w]
    linarith
  have hC : IsCompact {W : Matrix N N ℝ | opNorm W ≤ 1 ∧ frobInner W w ≤ 0} :=
    (a_isCompact_ball 1).of_isClosed_subset
      ((isClosed_le a_continuous_opNorm continuous_const).inter
        (isClosed_le (a_continuous_inner _) continuous_const))
      fun W hW => hW.1
  have h0C : opNorm (0 : Matrix N N ℝ) ≤ 1 ∧ frobInner 0 w ≤ 0 := by
    refine ⟨by rw [gr_opNorm_zero]; exact zero_le_one, ?_⟩
    simp [frobInner]
  obtain ⟨Wm, hWm, hWmax⟩ :=
    hC.exists_isMaxOn ⟨0, h0C⟩ (a_continuous_inner (lowRank U V σ)).continuousOn
  have hnn : 0 ≤ nucNorm w := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hXnn : 0 ≤ nucNorm (lowRank U V σ) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hdual : ∀ Z Y : Matrix N N ℝ, opNorm Z ≤ 1 → 0 ≤ nucNorm Y →
      frobInner Z Y ≤ nucNorm Y := fun Z Y hZ hY =>
    (frobInner_le_opNorm_mul_nucNorm Z Y).trans (mul_le_of_le_one_left hY hZ)
  have hlow : ∀ t : ℝ, 0 < t →
      nucNorm (lowRank U V σ) - t * nucNorm w ≤ frobInner Wm (lowRank U V σ) := by
    intro t ht
    obtain ⟨Wt, hWt, hWtY, -, -⟩ := exists_norming (lowRank U V σ - t • w)
    have hfeas : SupportedOn E (lowRank U V σ - t • w - lowRank U V σ) := by
      intro i j h
      simp [hw, a_restrict, h]
    have h1 := hmin _ hfeas
    rw [← hWtY, a_inner_sub_right, a_inner_smul_right] at h1
    have h2 := hdual Wt _ hWt hXnn
    have h3 : t * frobInner Wt w ≤ 0 := by linarith
    have h4 : frobInner Wt w ≤ 0 := by
      by_contra h
      exact absurd h3 (not_le.mpr (mul_pos ht (not_le.mp h)))
    have h5 := hdual (-Wt) w ((a_opNorm_neg Wt).le.trans hWt) hnn
    rw [a_inner_neg_left] at h5
    have h6 : -(t * nucNorm w) ≤ t * frobInner Wt w := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h7 : frobInner Wt (lowRank U V σ) ≤ frobInner Wm (lowRank U V σ) :=
      isMaxOn_iff.mp hWmax Wt ⟨hWt, h4⟩
    linarith
  have hge : nucNorm (lowRank U V σ) ≤ frobInner Wm (lowRank U V σ) := by
    by_contra h
    have hgap : 0 < nucNorm (lowRank U V σ) - frobInner Wm (lowRank U V σ) :=
      sub_pos.mpr (not_le.mp h)
    have hD : 0 < nucNorm w + 1 := by linarith
    have ht := div_pos hgap hD
    have h1 := hlow _ ht
    have h2 : (nucNorm (lowRank U V σ) - frobInner Wm (lowRank U V σ)) / (nucNorm w + 1)
          * (nucNorm w + 1)
        = nucNorm (lowRank U V σ) - frobInner Wm (lowRank U V σ) := div_mul_cancel₀ _ hD.ne'
    generalize (nucNorm (lowRank U V σ) - frobInner Wm (lowRank U V σ)) / (nucNorm w + 1) = q
      at h1 h2 ht
    nlinarith
  have hWmK : frobInner Wm (lowRank U V σ) = ∑ k, σ k :=
    le_antisymm ((hdual Wm _ hWm.1 hXnn).trans_eq hnuc) (hnuc.symm.trans_le hge)
  have hww : frobInner w w = 0 := by
    refine le_antisymm ((step1 Wm hWm.1 hWmK).trans hWm.2) ?_
    rw [gr_frobInner_self]
    positivity
  have hw0 : w = 0 := by
    rw [gr_frobInner_self] at hww
    exact gr_frobNorm_eq_zero _ (pow_eq_zero_iff two_ne_zero |>.mp hww)
  obtain ⟨hB, hn⟩ := subgradient_structure U V σ hU hV hσ W₀ hW₀.1 hW₀.2
  have hcert : IsCertificate U V E (W₀ - polarFactor U V) := by
    refine ⟨hB, fun q hq => ?_⟩
    have h : w q.1 q.2 = 0 := by rw [hw0, Matrix.zero_apply]
    rw [add_sub_cancel]
    simpa [hw, a_restrict, hq] using h
  exact iInf₂_le_of_le _ hcert (ENNReal.ofReal_le_one.mpr hn)

/-- The deterministic step of the converse half of Theorem 1: if `C > 1`, some feasible matrix has a
smaller nuclear norm than `X`. -/
theorem not_minimizer_of_one_lt_certNorm (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k) (E : Set (N × N)) (hC : 1 < certNorm U V E) :
    ∃ Y : Matrix N N ℝ, SupportedOn E (Y - lowRank U V σ) ∧
      nucNorm Y < nucNorm (lowRank U V σ) := by
  have h : ¬ IsCompletionMinimizer (lowRank U V σ) E := fun hm =>
    absurd ((minimizer_iff_certNorm_le_one U V σ hU hV hσ E).mp hm) (not_le.mpr hC)
  unfold IsCompletionMinimizer at h
  push Not at h
  exact h

end Frames

/-- The frame `(3/5, 4/5)ᵀ`, used on both sides in the instances below. -/
def exFrame : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]

/-- `exFrame` has orthonormal columns. -/
theorem exFrame_orthonormal : exFrameᵀ * exFrame = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [exFrame, Matrix.mul_apply, Fin.sum_univ_two]

/-- The projection `1 - U Uᵀ` of the frame `exFrame`. -/
def a_exP : Matrix (Fin 2) (Fin 2) ℝ := !![16 / 25, -(12 / 25); -(12 / 25), 9 / 25]

/-- The coefficient of a matrix along `a_exP`. -/
def a_exC (Z : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  16 / 25 * Z 0 0 - 12 / 25 * Z 0 1 - 12 / 25 * Z 1 0 + 9 / 25 * Z 1 1

/-- `a_exP` is the complementary projection of `exFrame`. -/
lemma a_exP_eq : 1 - exFrame * exFrameᵀ = a_exP := by
  have h0 : exFrame 0 0 = 3 / 5 := rfl
  have h1 : exFrame 1 0 = 4 / 5 := rfl
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  all_goals norm_num [a_exP, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- `a_exP` is idempotent. -/
lemma a_exP_mul : a_exP * a_exP = a_exP := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [a_exP, Matrix.mul_apply, Fin.sum_univ_two]

/-- `a_exP` is symmetric. -/
lemma a_exP_transpose : a_exPᵀ = a_exP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a_exP]

/-- The normal projection for `exFrame` has rank one. -/
lemma a_exProj (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    normalProj exFrame exFrame Z = a_exC Z • a_exP := by
  unfold normalProj
  rw [a_exP_eq]
  have h00 : a_exP 0 0 = 16 / 25 := rfl
  have h01 : a_exP 0 1 = -(12 / 25) := rfl
  have h10 : a_exP 1 0 = -(12 / 25) := rfl
  have h11 : a_exP 1 1 = 9 / 25 := rfl
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, a_exC,
    h00, h01, h10, h11]
  all_goals ring

/-- `C` for one erased cell of `exFrame`, from the coefficient forced by that cell. -/
lemma a_exCertNorm (q : Fin 2 × Fin 2) (c : ℝ)
    (hc : ∀ t : ℝ, (polarFactor exFrame exFrame + t • a_exP) q.1 q.2 = 0 ↔ t = c)
    (hC : a_exC (c • a_exP) = c) :
    certNorm exFrame exFrame {q} = ENNReal.ofReal |c| := by
  have h0 : IsCertificate exFrame exFrame {q} (c • a_exP) := by
    refine ⟨by rw [a_exProj, hC], fun r hr => ?_⟩
    rw [Set.mem_singleton_iff.mp hr]
    exact (hc c).mpr rfl
  have huniq : ∀ Z, IsCertificate exFrame exFrame {q} Z → Z = c • a_exP := by
    intro Z hZ
    have e : Z = a_exC Z • a_exP := hZ.1.symm.trans (a_exProj Z)
    have h := hZ.2 q (Set.mem_singleton q)
    rw [e] at h
    rw [(hc _).mp h] at e
    exact e
  have hP : opNorm a_exP = 1 := by
    refine a_opNorm_eq_one _ (by rw [a_exP_transpose, a_exP_mul]) fun h => ?_
    have h00 := congrFun (congrFun h 0) 0
    norm_num [a_exP] at h00
  have hn : opNorm (c • a_exP) = |c| := by rw [a_opNorm_smul, hP, mul_one]
  rw [← hn]
  refine le_antisymm (iInf₂_le_of_le _ h0 le_rfl) (le_iInf₂ fun Z hZ => ?_)
  rw [huniq Z hZ]

/-- For the frame `(3/5, 4/5)ᵀ` and the erased cell `(0, 0)`, `C = 9/16 < 1`. -/
theorem certNorm_exFrame_zero :
    certNorm exFrame exFrame {(0, 0)} = ENNReal.ofReal (9 / 16) := by
  have hS : polarFactor exFrame exFrame 0 0 = 9 / 25 := by
    norm_num [polarFactor, exFrame, Matrix.mul_apply]
  have hP : a_exP 0 0 = 16 / 25 := by norm_num [a_exP]
  have h := a_exCertNorm (0, 0) (-(9 / 16)) (fun t => by
    dsimp only
    rw [Matrix.add_apply, Matrix.smul_apply, hS, hP, smul_eq_mul]
    constructor <;> intro ht <;> linarith) (by norm_num [a_exC, a_exP])
  rw [h]
  norm_num

/-- For the same frame, the erased cell `(0, 0)` has the gap `g = 256/625`. -/
theorem erasureGap_exFrame_zero : ErasureGap exFrame exFrame {(0, 0)} (256 / 625) := by
  intro H hH
  have h01 : H 0 1 = 0 := hH 0 1 (by simp)
  have h10 : H 1 0 = 0 := hH 1 0 (by simp)
  have h11 : H 1 1 = 0 := hH 1 1 (by simp)
  have p00 : a_exP 0 0 = 16 / 25 := rfl
  rw [← gr_frobInner_self, a_exProj]
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, a_exC, h01, h10, h11, p00]
  exact le_of_eq (by ring)

/-- The hypotheses of `unique_of_certNorm_lt_one` hold together: with the cell `(0, 0)` erased, every
target with the singular frame `exFrame` is the unique minimizer. -/
theorem recovery_exFrame (σ : Fin 1 → ℝ) (hσ : ∀ k, 0 ≤ σ k) :
    IsUniqueCompletionMinimizer (lowRank exFrame exFrame σ) {(0, 0)} := by
  refine unique_of_certNorm_lt_one _ _ σ exFrame_orthonormal exFrame_orthonormal hσ _ (256 / 625)
    (by norm_num) erasureGap_exFrame_zero ?_
  rw [certNorm_exFrame_zero, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)

/-- For the same frame and the erased cell `(1, 1)`, `C = 16/9 > 1`. -/
theorem certNorm_exFrame_one :
    certNorm exFrame exFrame {(1, 1)} = ENNReal.ofReal (16 / 9) := by
  have hS : polarFactor exFrame exFrame 1 1 = 16 / 25 := by
    norm_num [polarFactor, exFrame, Matrix.mul_apply]
  have hP : a_exP 1 1 = 9 / 25 := by norm_num [a_exP]
  have h := a_exCertNorm (1, 1) (-(16 / 9)) (fun t => by
    dsimp only
    rw [Matrix.add_apply, Matrix.smul_apply, hS, hP, smul_eq_mul]
    constructor <;> intro ht <;> linarith) (by norm_num [a_exC, a_exP])
  rw [h]
  norm_num

end

end SICompletion

end
