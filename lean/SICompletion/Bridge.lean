module

public import SICompletion.Interpolation
public import SICompletion.Weighted

/-!
# The real and the complex forms of the interpolation map

`Interpolation.lean` works with real matrices, `Resolvent.lean` with the complex resolvent. The two
statements here identify the gap conditions and the interpolation maps of the two files.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

/-- The adjoint of a real matrix read as a complex one is its transpose. -/
theorem s_conjTranspose_map {n : Type*} (A : Matrix n n ℝ) :
    (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom := by
  ext i j
  simp

/-- The squared Euclidean norm of a real matrix applied to a complex vector splits into the real and
imaginary parts. -/
theorem s_sum_sq_map {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℂ) :
    ∑ i, ‖(A.map Complex.ofRealHom *ᵥ x) i‖ ^ 2
      = (A *ᵥ fun j => (x j).re) ⬝ᵥ (A *ᵥ fun j => (x j).re)
        + (A *ᵥ fun j => (x j).im) ⬝ᵥ (A *ᵥ fun j => (x j).im) := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hre : ((A.map Complex.ofRealHom *ᵥ x) i).re = (A *ᵥ fun j => (x j).re) i := by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : ((A.map Complex.ofRealHom *ᵥ x) i).im = (A *ᵥ fun j => (x j).im) i := by
    simp [mulVec, dotProduct, Complex.im_sum]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]

/-- A bound on real vectors bounds the complex operator norm. -/
theorem s_norm_map_sq_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ y : n → ℝ, (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ c * (y ⬝ᵥ y)) :
    ‖A.map Complex.ofRealHom‖ ^ 2 ≤ c := by
  have hb : ‖A.map Complex.ofRealHom‖ ≤ Real.sqrt c := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hc, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    have hx : ∑ i, ‖x i‖ ^ 2 = (fun j => (x j).re) ⬝ᵥ (fun j => (x j).re)
        + (fun j => (x j).im) ⬝ᵥ (fun j => (x j).im) := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]
    rw [s_sum_sq_map, hx, mul_add]
    exact add_le_add (h _) (h _)
  calc ‖A.map Complex.ofRealHom‖ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = c := Real.sq_sqrt hc

/-- The complex operator norm bounds the action on real vectors. -/
theorem s_dot_le_norm_map {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (y : n → ℝ) :
    (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ ‖A.map Complex.ofRealHom‖ ^ 2 * (y ⬝ᵥ y) := by
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℂ n, x = WithLp.toLp 2 (fun j => (y j : ℂ)) := ⟨_, rfl⟩
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofRealHom)).le_opNorm x
  rw [← Matrix.cstar_norm_def] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simp only [Matrix.ofLp_toEuclideanCLM] at h2
  have hre : (fun j => (x j).re) = y := by
    funext j
    simp [hx]
  have him : (fun j => (x j).im) = 0 := by
    funext j
    simp [hx]
  have hn : ∑ i, ‖x i‖ ^ 2 = y ⬝ᵥ y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hx, sq]
  rw [s_sum_sq_map, hre, him, hn, mulVec_zero, dotProduct_zero, add_zero] at h2
  exact h2

/-- The inverse of a real matrix read as a complex one, singular or not. -/
theorem s_map_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A⁻¹.map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
  by_cases h : IsUnit A.det
  · symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · have h0 : A.det = 0 := by
      by_contra hne
      exact h (isUnit_iff_ne_zero.mpr hne)
    have h' : ¬IsUnit (A.map Complex.ofRealHom).det := by
      have e : (A.map Complex.ofRealHom).det = Complex.ofRealHom A.det :=
        (RingHom.map_det Complex.ofRealHom A).symm
      rw [e, h0, map_zero]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      Matrix.map_zero _ (map_zero _)]

/-- For an idempotent `M`, `M (1 - M H M)⁻¹ M = M (1 - H M)⁻¹`, whether or not the matrices are
invertible. -/
theorem s_mask_inv {n : Type*} [Fintype n] [DecidableEq n] (M H : Matrix n n ℝ)
    (hMM : M * M = M) : M * (1 - M * H * M)⁻¹ * M = M * (1 - H * M)⁻¹ := by
  have hdet : (1 - M * H * M).det = (1 - H * M).det := by
    rw [Matrix.mul_assoc, Matrix.det_one_sub_mul_comm, Matrix.mul_assoc, hMM]
  by_cases h : IsUnit (1 - H * M).det
  · have h' : IsUnit (1 - M * H * M).det := hdet ▸ h
    have hc : (1 - M * H * M) * M = M * (1 - H * M) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc (M * H), hMM, Matrix.mul_assoc]
    have e : (1 - M * H * M)⁻¹ * M = M * (1 - H * M)⁻¹ := by
      calc (1 - M * H * M)⁻¹ * M
          = (1 - M * H * M)⁻¹ * (M * (1 - H * M)) * (1 - H * M)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ h]
        _ = M * (1 - H * M)⁻¹ := by
            rw [← hc, Matrix.nonsing_inv_mul_cancel_left _ _ h']
    rw [Matrix.mul_assoc M (1 - M * H * M)⁻¹ M, e, ← Matrix.mul_assoc, hMM]
  · have h' : ¬IsUnit (1 - M * H * M).det := hdet ▸ h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype N] [DecidableEq K] in
/-- `kronC` is the complex form of `cellB`. -/
theorem s_kronC_cell (U V : Matrix N K ℝ) :
    kronC (1 - U * Uᵀ) (1 - V * Vᵀ) = (cellB U V).map Complex.ofRealHom := rfl

omit [Fintype N] [DecidableEq K] in
/-- `kronCompl` is the complex form of `cellH`. -/
theorem s_kronCompl_cell (U V : Matrix N K ℝ) :
    kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ) = (cellH U V).map Complex.ofRealHom := by
  rw [kronCompl, s_kronC_cell, cellH, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [Fintype N] [Fintype K] [DecidableEq K] in
/-- `mask` is the complex form of `cellMask`. -/
theorem s_mask_cell (I : Finset (N × N)) : mask I = (cellMask I).map Complex.ofRealHom := by
  ext x y
  simp only [mask, cellMask, map_apply, diagonal_apply]
  split_ifs <;> simp

/-- The two forms of the gap (8) agree for `g ≤ 1`: `g ‖Y‖_F² ≤ ⟨Y, B Y⟩` for every `Y` supported on `I`
exactly when `‖M H M‖ ≤ 1 - g`. (For empty `I` and `g > 1` the first holds and the second does not.) -/
theorem erasureGap_iff_hasGap (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : g ≤ 1) :
    ErasureGap U V (↑I) g ↔ HasGap (kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ)) g I := by
  have hMM := a_cellMask_mul_self (N := N) I
  have hMt := a_cellMask_transpose (N := N) I
  have hHt : (cellH U V)ᵀ = cellH U V := by
    rw [cellH, transpose_sub, transpose_one, a_cellB_transpose]
  have hHH : cellH U V * cellH U V = cellH U V :=
    (IsIdempotentElem.one_sub (a_cellB_mul_self U V hU hV)).eq
  have hnorm : ‖mask I * kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ) * mask I‖
      = ‖(cellH U V * cellMask I).map Complex.ofRealHom‖ ^ 2 := by
    have e : mask I * kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ) * mask I
        = ((cellH U V * cellMask I).map Complex.ofRealHom)ᴴ
          * (cellH U V * cellMask I).map Complex.ofRealHom := by
      rw [s_conjTranspose_map, s_mask_cell, s_kronCompl_cell, ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.map_mul, transpose_mul, hHt, hMt]
      congr 1
      rw [Matrix.mul_assoc (cellMask I) (cellH U V) (cellH U V * cellMask I),
        ← Matrix.mul_assoc (cellH U V) (cellH U V), hHH, Matrix.mul_assoc]
    rw [e, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hsq : ∀ y : N × N → ℝ,
      ((cellH U V * cellMask I) *ᵥ y) ⬝ᵥ ((cellH U V * cellMask I) *ᵥ y)
        = (cellMask I *ᵥ y) ⬝ᵥ (cellMask I *ᵥ y)
          - (cellMask I *ᵥ y) ⬝ᵥ (cellB U V *ᵥ (cellMask I *ᵥ y)) := by
    intro y
    rw [← mulVec_mulVec]
    generalize cellMask I *ᵥ y = u
    rw [← a_dot_sym _ hHt, mulVec_mulVec, hHH, cellH, sub_mulVec, one_mulVec, dotProduct_sub]
  unfold HasGap
  rw [hnorm]
  constructor
  · intro hgap
    refine s_norm_map_sq_le _ _ (sub_nonneg.mpr hg) fun y => ?_
    have hMu : cellMask I *ᵥ (cellMask I *ᵥ y) = cellMask I *ᵥ y := by
      rw [mulVec_mulVec, hMM]
    have h1 := a_gap U V I g hgap _ hMu
    have h2 : (cellMask I *ᵥ y) ⬝ᵥ (cellMask I *ᵥ y) ≤ y ⬝ᵥ y := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [cellMask, mulVec_diagonal]
      split_ifs
      · simp
      · simpa using mul_self_nonneg (y c)
    rw [hsq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hg))
    linarith
  · intro hn Y hY
    have hMy : cellMask I *ᵥ cellVec Y = cellVec Y := by
      funext c
      rw [cellMask, mulVec_diagonal]
      split_ifs with hc
      · rw [one_mul]
      · rw [zero_mul]
        exact (hY c.1 c.2 (by simpa using hc)).symm
    have h1 : frobNorm Y ^ 2 = cellVec Y ⬝ᵥ cellVec Y := by
      unfold frobNorm
      rw [Real.sq_sqrt (by positivity)]
      simp only [dotProduct, cellVec, Fintype.sum_prod_type, sq]
    have h2 : frobInner Y (normalProj U V Y) = cellVec Y ⬝ᵥ (cellB U V *ᵥ cellVec Y) := by
      rw [mulVec_cellB, cert_frobInner_eq]
      simp only [dotProduct, cellVec, Fintype.sum_prod_type]
    have h3 := s_dot_le_norm_map (cellH U V * cellMask I) (cellVec Y)
    rw [hsq, hMy] at h3
    have h4 : 0 ≤ cellVec Y ⬝ᵥ cellVec Y :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h5 := h3.trans (mul_le_mul_of_nonneg_right hn h4)
    rw [h1, h2]
    linarith

set_option linter.unusedSectionVars false in
/-- The interpolation map `L = B M (I - M H M)⁻¹ M` of Section 5 is `B F(1)` of Section 3. No gap is
assumed: the two matrices to be inverted are singular together. -/
theorem interpMap_eq_resF (U V : Matrix N K ℝ) (I : Finset (N × N)) :
    (interpMap U V I).map Complex.ofReal =
      kronC (1 - U * Uᵀ) (1 - V * Vᵀ) * resF (kronCompl (1 - U * Uᵀ) (1 - V * Vᵀ)) 1 I := by
  have hreal : interpMap U V I
      = cellB U V * (cellMask I * (1 - cellH U V * cellMask I)⁻¹) := by
    rw [← s_mask_inv _ _ (a_cellMask_mul_self (N := N) I)]
    simp only [interpMap, Matrix.mul_assoc]
  have hsub : (1 - cellH U V * cellMask I).map Complex.ofRealHom
      = 1 - (cellH U V).map Complex.ofRealHom * (cellMask I).map Complex.ofRealHom := by
    simp only [← RingHom.mapMatrix_apply, map_sub, map_one, map_mul]
  change (interpMap U V I).map Complex.ofRealHom = _
  rw [hreal, resF, resA, one_smul, s_kronC_cell, s_kronCompl_cell, s_mask_cell, Matrix.map_mul,
    Matrix.map_mul, s_map_inv, hsub]

end

end SICompletion

end
