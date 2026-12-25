module

public import SICompletion.Certificate

/-!
# General facts used for the converse half of Theorem 1

Compactness and continuity for the operator norm, bilinearity of the trace inner product, restriction
of a matrix to the erased cells, and the columns of a contraction.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

section a_Topology

open scoped Matrix.Norms.L2Operator

/-- Balls of the operator norm are compact. -/
lemma a_isCompact_ball (r : ℝ) : IsCompact {Z : Matrix N N ℝ | opNorm Z ≤ r} := by
  have : ProperSpace (Matrix N N ℝ) := FiniteDimensional.proper_real (Matrix N N ℝ)
  have h : {Z : Matrix N N ℝ | opNorm Z ≤ r} = Metric.closedBall 0 r := by
    ext Z
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact Iff.rfl
  rw [h]
  exact isCompact_closedBall 0 r

/-- The operator norm is continuous. -/
lemma a_continuous_opNorm : Continuous (fun Z : Matrix N N ℝ => opNorm Z) :=
  continuous_norm

/-- Contractions form a convex set. -/
lemma a_opNorm_segment (A B : Matrix N N ℝ) (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : opNorm (A + s • (B - A)) ≤ 1 := by
  have hA' : ‖A‖ ≤ 1 := hA
  have hB' : ‖B‖ ≤ 1 := hB
  have e : A + s • (B - A) = (1 - s) • A + s • B := by module
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  change ‖A + s • (B - A)‖ ≤ 1
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs0]
  have h1 := mul_le_mul_of_nonneg_left hA' h1s
  have h2 := mul_le_mul_of_nonneg_left hB' hs0
  linarith

/-- The operator norm of a transpose. -/
lemma a_opNorm_transpose (W : Matrix N N ℝ) : opNorm Wᵀ = opNorm W := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose W

/-- The operator norm of a negation. -/
lemma a_opNorm_neg (W : Matrix N N ℝ) : opNorm (-W) = opNorm W :=
  norm_neg W

/-- The operator norm is homogeneous. -/
lemma a_opNorm_smul (c : ℝ) (W : Matrix N N ℝ) : opNorm (c • W) = |c| * opNorm W := by
  change ‖c • W‖ = |c| * ‖W‖
  rw [norm_smul, Real.norm_eq_abs]

/-- A nonzero matrix `P` with `Pᵀ P = P` has operator norm one. -/
lemma a_opNorm_eq_one (P : Matrix N N ℝ) (h : Pᵀ * P = P) (h0 : P ≠ 0) : opNorm P = 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h] at h1
  have h2 : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  change ‖P‖ = 1
  exact mul_right_cancel₀ h2 (h1.symm.trans (one_mul _).symm)

end a_Topology

/-- The certificates for `E` form a closed set. -/
lemma a_isClosed_cert (U V : Matrix N K ℝ) (E : Set (N × N)) :
    IsClosed {Z : Matrix N N ℝ | IsCertificate U V E Z} := by
  have h1 : IsClosed {Z : Matrix N N ℝ | normalProj U V Z = Z} :=
    isClosed_eq ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
      continuous_id
  have h2 : IsClosed {Z : Matrix N N ℝ | ∀ q ∈ E, (polarFactor U V + Z) q.1 q.2 = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_const.add continuous_id).matrix_elem q.1 q.2) continuous_const
  exact h1.inter h2

omit [DecidableEq N] in
/-- The trace inner product is symmetric. -/
lemma a_inner_comm (A B : Matrix N N ℝ) : frobInner A B = frobInner B A := by
  rw [gr_frobInner_eq_sum, gr_frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq N] in
/-- The trace inner product is homogeneous on the left. -/
lemma a_inner_smul_left (s : ℝ) (A B : Matrix N N ℝ) :
    frobInner (s • A) B = s * frobInner A B := by
  unfold frobInner
  rw [transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

omit [DecidableEq N] in
/-- The trace inner product is homogeneous on the right. -/
lemma a_inner_smul_right (s : ℝ) (A B : Matrix N N ℝ) :
    frobInner A (s • B) = s * frobInner A B := by
  rw [a_inner_comm, a_inner_smul_left, a_inner_comm]

omit [DecidableEq N] in
/-- The trace inner product of a difference on the right. -/
lemma a_inner_sub_right (A B C : Matrix N N ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_sub, trace_sub]

omit [DecidableEq N] in
/-- The trace inner product of a negation on the left. -/
lemma a_inner_neg_left (A B : Matrix N N ℝ) : frobInner (-A) B = -frobInner A B := by
  unfold frobInner
  rw [transpose_neg, Matrix.neg_mul, trace_neg]

omit [DecidableEq N] in
/-- The trace inner product with a fixed right factor is continuous. -/
lemma a_continuous_inner (B : Matrix N N ℝ) :
    Continuous (fun W : Matrix N N ℝ => frobInner W B) :=
  ((continuous_id.matrix_transpose).matrix_mul continuous_const).matrix_trace

open Classical in
/-- The matrix `W` with the entries outside `E` set to zero. -/
noncomputable def a_restrict (E : Set (N × N)) (W : Matrix N N ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j => if (i, j) ∈ E then W i j else 0

omit [Fintype N] [DecidableEq N] in
/-- Restriction is continuous. -/
lemma a_continuous_restrict (E : Set (N × N)) :
    Continuous (fun W : Matrix N N ℝ => a_restrict E W) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : (i, j) ∈ E
  · have e : (fun W : Matrix N N ℝ => a_restrict E W i j) = fun W => W i j := by
      funext W
      simp [a_restrict, h]
    rw [e]
    exact continuous_id.matrix_elem i j
  · have e : (fun W : Matrix N N ℝ => a_restrict E W i j) = fun _ => (0 : ℝ) := by
      funext W
      simp [a_restrict, h]
    rw [e]
    exact continuous_const

omit [Fintype N] [DecidableEq N] in
/-- Restriction along a segment. -/
lemma a_restrict_segment (E : Set (N × N)) (A B : Matrix N N ℝ) (s : ℝ) :
    a_restrict E (A + s • (B - A)) = a_restrict E A + s • (a_restrict E B - a_restrict E A) := by
  ext i j
  by_cases h : (i, j) ∈ E <;> simp [a_restrict, h]

omit [DecidableEq N] in
/-- Against a restricted matrix only the entries in `E` matter. -/
lemma a_inner_restrict (E : Set (N × N)) (A B : Matrix N N ℝ) :
    frobInner A (a_restrict E B) = frobInner (a_restrict E A) (a_restrict E B) := by
  rw [gr_frobInner_eq_sum, gr_frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i, j) ∈ E <;> simp [a_restrict, h]

section a_Columns

variable [DecidableEq K]

/-- The projection `1 - U Uᵀ` does not increase length. -/
lemma a_proj_dot (U : Matrix N K ℝ) (hU : Uᵀ * U = 1) (v : N → ℝ) :
    ((1 - U * Uᵀ) *ᵥ v) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) ≤ v ⬝ᵥ v := by
  have h : v ⬝ᵥ ((U * Uᵀ) *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h0 : 0 ≤ (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [gr_dot_mulVec, gr_proj_transpose, gr_proj_idem U hU, sub_mulVec, one_mulVec,
    dotProduct_sub, h]
  linarith

omit [DecidableEq N] in
/-- The pairing of `W` with `U diag(σ) Vᵀ` column by column. -/
lemma a_pair (U V : Matrix N K ℝ) (σ : K → ℝ) (W : Matrix N N ℝ) :
    frobInner W (lowRank U V σ) = ∑ k, (Vᵀ * (Wᵀ * U)) k k * σ k := by
  unfold frobInner lowRank
  rw [← Matrix.mul_assoc, trace_mul_comm,
    show Vᵀ * (Wᵀ * (U * diagonal σ)) = (Vᵀ * (Wᵀ * U)) * diagonal σ by
      simp only [Matrix.mul_assoc]]
  simp only [trace, diag, mul_diagonal]

omit [Fintype K] in
/-- For a contraction `W` each column pairing is at most one, and equality forces `W v_k = u_k`,
with `u_k`, `v_k` the columns of `U`, `V`. -/
lemma a_col (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (W : Matrix N N ℝ)
    (hW : opNorm W ≤ 1) (k : K) :
    (Vᵀ * (Wᵀ * U)) k k ≤ 1 ∧ ((Vᵀ * (Wᵀ * U)) k k = 1 → ∀ i, (W * V) i k = U i k) := by
  have e : (Vᵀ * (Wᵀ * U)) k k = (W *ᵥ fun i => V i k) ⬝ᵥ (fun i => U i k) := by
    rw [show Vᵀ * (Wᵀ * U) = (W * V)ᵀ * U by rw [transpose_mul, Matrix.mul_assoc]]
    rfl
  have hv : (fun i => V i k) ⬝ᵥ (fun i => V i k) = 1 := by
    have h1 : (Vᵀ * V) k k = 1 := by rw [hV, one_apply_eq]
    exact h1
  have hu : (fun i => U i k) ⬝ᵥ (fun i => U i k) = 1 := by
    have h1 : (Uᵀ * U) k k = 1 := by rw [hU, one_apply_eq]
    exact h1
  have ha := gr_dot_le W hW (fun i => V i k)
  rw [hv] at ha
  have hpos : 0 ≤ ((W *ᵥ fun i => V i k) - fun i => U i k) ⬝ᵥ
      ((W *ᵥ fun i => V i k) - fun i => U i k) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hexp : ((W *ᵥ fun i => V i k) - fun i => U i k) ⬝ᵥ
      ((W *ᵥ fun i => V i k) - fun i => U i k) =
      (W *ᵥ fun i => V i k) ⬝ᵥ (W *ᵥ fun i => V i k)
        - 2 * ((W *ᵥ fun i => V i k) ⬝ᵥ fun i => U i k) + 1 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (fun i => U i k) (W *ᵥ fun i => V i k), hu]
    ring
  rw [e]
  refine ⟨by linarith, fun h i => ?_⟩
  have h0 : ((W *ᵥ fun i => V i k) - fun i => U i k) ⬝ᵥ
      ((W *ᵥ fun i => V i k) - fun i => U i k) = 0 :=
    le_antisymm (by linarith) hpos
  exact congrFun (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)) i

end a_Columns

end SICompletion

end
