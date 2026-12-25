module

public import SICompletion.Certificate

/-!
# The interpolation map and the thinned certificate (Section 5)

The cell space is `N × N`, and a matrix `Y` is the vector `cellVec Y`, `(i, j) ↦ Y i j`. In these
coordinates the paper's `B` is `cellB = (1 - U Uᵀ) ⊗ (1 - V Vᵀ)`, `H = 1 - B` is `cellH`, and the diagonal
projection `M` onto the erased cells `I` is `cellMask I`. The interpolation map of Section 5 is
`L = B M (1 - M H M)⁻¹ M`, and `interpCol U V I p` is its column at the cell `p`, reshaped to a matrix.
-/

@[expose] public section

namespace SICompletion

open Matrix MCThreshold
open scoped ENNReal Kronecker

noncomputable section

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]

/-- The vectorization of a matrix over the cells, row index first. -/
def cellVec (Y : Matrix N N ℝ) : N × N → ℝ := fun c => Y c.1 c.2

/-- The normal projection `B = P ⊗ Q` on the cell space, `P = 1 - U Uᵀ`, `Q = 1 - V Vᵀ`. -/
def cellB (U V : Matrix N K ℝ) : Matrix (N × N) (N × N) ℝ :=
  (1 - U * Uᵀ) ⊗ₖ (1 - V * Vᵀ)

/-- `H = 1 - B` on the cell space. -/
def cellH (U V : Matrix N K ℝ) : Matrix (N × N) (N × N) ℝ := 1 - cellB U V

/-- The diagonal projection `M` onto the cells of `I`. -/
def cellMask (I : Finset (N × N)) : Matrix (N × N) (N × N) ℝ :=
  diagonal fun c => if c ∈ I then 1 else 0

/-- The interpolation map `L = B M (1 - M H M)⁻¹ M` of Section 5. -/
def interpMap (U V : Matrix N K ℝ) (I : Finset (N × N)) : Matrix (N × N) (N × N) ℝ :=
  cellB U V * cellMask I * (1 - cellMask I * cellH U V * cellMask I)⁻¹ * cellMask I

/-- The column of `L` at the cell `p`, reshaped to a matrix. -/
def interpCol (U V : Matrix N K ℝ) (I : Finset (N × N)) (p : N × N) : Matrix N N ℝ :=
  Matrix.of fun i j => interpMap U V I (i, j) p

/-- `cellB` is the operator `B` of Section 1 in cell coordinates. This fixes the index order. -/
theorem mulVec_cellB (U V : Matrix N K ℝ) (Y : Matrix N N ℝ) :
    cellB U V *ᵥ cellVec Y = cellVec (normalProj U V Y) := by
  unfold cellB normalProj
  have hQ : (1 - V * Vᵀ)ᵀ = 1 - V * Vᵀ := gr_proj_transpose V
  generalize 1 - V * Vᵀ = Q at hQ ⊢
  generalize 1 - U * Uᵀ = P
  funext c
  obtain ⟨i, j⟩ := c
  simp only [cellVec, mulVec, dotProduct, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hb : Q b j = Q j b := congrFun (congrFun hQ j) b
  rw [hb]
  ring

section Frames

variable [DecidableEq K]

/-- `M M = M`. -/
theorem a_cellMask_mul_self (I : Finset (N × N)) : cellMask I * cellMask I = cellMask I := by
  unfold cellMask
  rw [diagonal_mul_diagonal]
  congr 1
  funext c
  split_ifs <;> simp

/-- Symmetric matrices move across the dot product. -/
theorem a_dot_sym {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A) (x y : n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [Fintype N] in
/-- `M` is symmetric. -/
theorem a_cellMask_transpose (I : Finset (N × N)) : (cellMask I)ᵀ = cellMask I :=
  diagonal_transpose _

omit [Fintype N] [DecidableEq K] in
/-- `B` is symmetric. -/
theorem a_cellB_transpose (U V : Matrix N K ℝ) : (cellB U V)ᵀ = cellB U V := by
  have hP : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := gr_proj_transpose U
  have hQ : (1 - V * Vᵀ)ᵀ = 1 - V * Vᵀ := gr_proj_transpose V
  unfold cellB
  ext c d
  have h1 : (1 - U * Uᵀ : Matrix N N ℝ) d.1 c.1 = (1 - U * Uᵀ : Matrix N N ℝ) c.1 d.1 :=
    congrFun (congrFun hP c.1) d.1
  have h2 : (1 - V * Vᵀ : Matrix N N ℝ) d.2 c.2 = (1 - V * Vᵀ : Matrix N N ℝ) c.2 d.2 :=
    congrFun (congrFun hQ c.2) d.2
  simp only [transpose_apply, kroneckerMap_apply, h1, h2]

omit [DecidableEq K] in
/-- For `M x = x`, `x ⬝ M H M x = x ⬝ x - x ⬝ B x`. -/
theorem a_dot_MHM (U V : Matrix N K ℝ) (I : Finset (N × N)) (x : N × N → ℝ)
    (hx : cellMask I *ᵥ x = x) :
    x ⬝ᵥ ((cellMask I * cellH U V * cellMask I) *ᵥ x) =
      x ⬝ᵥ x - x ⬝ᵥ (cellB U V *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, hx, a_dot_sym _ (a_cellMask_transpose I), hx, cellH,
    sub_mulVec, one_mulVec, dotProduct_sub]

omit [DecidableEq K] in
/-- The erasure gap in cell coordinates. -/
theorem a_gap (U V : Matrix N K ℝ) (I : Finset (N × N)) (g : ℝ) (hgap : ErasureGap U V (↑I) g)
    (x : N × N → ℝ) (hx : cellMask I *ᵥ x = x) :
    g * (x ⬝ᵥ x) ≤ x ⬝ᵥ (cellB U V *ᵥ x) := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix N N ℝ, x = cellVec Y :=
    ⟨Matrix.of fun i j => x (i, j), rfl⟩
  have hsupp : SupportedOn (↑I) Y := by
    intro i j hij
    have h := congrFun hx (i, j)
    have hij' : (i, j) ∉ I := by simpa using hij
    rw [cellMask, mulVec_diagonal] at h
    simp only [hij', ↓reduceIte, zero_mul] at h
    exact h.symm
  have h1 : frobNorm Y ^ 2 = cellVec Y ⬝ᵥ cellVec Y := by
    unfold frobNorm
    rw [Real.sq_sqrt (by positivity)]
    simp only [dotProduct, cellVec, Fintype.sum_prod_type, sq]
  have h2 : frobInner Y (normalProj U V Y) = cellVec Y ⬝ᵥ (cellB U V *ᵥ cellVec Y) := by
    rw [mulVec_cellB, cert_frobInner_eq]
    simp only [dotProduct, cellVec, Fintype.sum_prod_type]
  rw [← h1, ← h2]
  exact hgap Y hsupp

/-- `B B = B`. -/
theorem a_cellB_mul_self (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    cellB U V * cellB U V = cellB U V := by
  unfold cellB
  rw [← Matrix.mul_kronecker_mul, gr_proj_idem U hU, gr_proj_idem V hV]

/-- On the gap event, `L` is a right inverse on the erased cells with normal range (Section 5):
`1 - M H M` is invertible, `B L = L` and `M L = M`. The set `I` may be empty. -/
theorem interpMap_spec (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g) :
    IsUnit (1 - cellMask I * cellH U V * cellMask I) ∧
      cellB U V * interpMap U V I = interpMap U V I ∧
      cellMask I * interpMap U V I = cellMask I := by
  have hMM := a_cellMask_mul_self (N := N) I
  have hBB := a_cellB_mul_self U V hU hV
  have hW : IsUnit (1 - cellMask I * cellH U V * cellMask I) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : (1 - cellMask I * cellH U V * cellMask I) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    rw [← sub_eq_zero]
    generalize x - y = z at h0 ⊢
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
    have hMz : cellMask I *ᵥ z = z := by
      conv_lhs => rw [h0]
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM]
      exact h0.symm
    have h1 : z ⬝ᵥ z = z ⬝ᵥ ((cellMask I * cellH U V * cellMask I) *ᵥ z) :=
      congrArg (z ⬝ᵥ ·) h0
    rw [a_dot_MHM U V I z hMz] at h1
    have h2 := a_gap U V I g hgap z hMz
    have h3 : z ⬝ᵥ z ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hg
    have h4 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    exact dotProduct_self_eq_zero.mp (le_antisymm h3 h4)
  refine ⟨hW, ?_, ?_⟩
  · simp only [interpMap, ← Matrix.mul_assoc, hBB]
  · have hMBM : cellMask I * cellB U V * cellMask I =
        cellMask I * (1 - cellMask I * cellH U V * cellMask I) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, cellH,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hMM, sub_sub_cancel]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hW
    unfold interpMap
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMBM,
      Matrix.mul_nonsing_inv_cancel_right _ _ hdet, hMM]

/-- An operator norm bound for `L` on the gap event: `‖L x‖² ≤ g⁻¹ ‖x‖²`. Sections 4 and 5 use weaker forms
of it. -/
theorem interpMap_norm (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g) (x : N × N → ℝ) :
    (interpMap U V I *ᵥ x) ⬝ᵥ (interpMap U V I *ᵥ x) ≤ g⁻¹ * (x ⬝ᵥ x) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (interpMap_spec U V hU hV I g hg hgap).1
  have hMM := a_cellMask_mul_self (N := N) I
  have hBB := a_cellB_mul_self U V hU hV
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - cellMask I * cellH U V * cellMask I)⁻¹ *ᵥ (cellMask I *ᵥ x) :=
    ⟨_, rfl⟩
  have hWw : (1 - cellMask I * cellH U V * cellMask I) *ᵥ w = cellMask I *ᵥ x := by
    rw [hw, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at hWw
  have hMw : cellMask I *ᵥ w = w := by
    conv_lhs => rw [hWw]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM]
    exact hWw.symm
  have hLx : interpMap U V I *ᵥ x = cellB U V *ᵥ w := by
    conv_rhs => rw [← hMw, hw]
    simp only [interpMap, mulVec_mulVec, Matrix.mul_assoc]
  have hsq : (cellB U V *ᵥ w) ⬝ᵥ (cellB U V *ᵥ w) = w ⬝ᵥ (cellB U V *ᵥ w) := by
    rw [← a_dot_sym _ (a_cellB_transpose U V), mulVec_mulVec, hBB]
  have hwx : w ⬝ᵥ (cellB U V *ᵥ w) = w ⬝ᵥ x := by
    have h1 : w ⬝ᵥ w =
        w ⬝ᵥ ((cellMask I * cellH U V * cellMask I) *ᵥ w + cellMask I *ᵥ x) :=
      congrArg (w ⬝ᵥ ·) hWw
    rw [dotProduct_add] at h1
    rw [a_dot_MHM U V I w hMw, a_dot_sym _ (a_cellMask_transpose I) w x, hMw] at h1
    linarith
  have hgw := a_gap U V I g hgap w hMw
  have hcs : (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
    simpa only [dotProduct, sq] using h
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hb : 0 ≤ w ⬝ᵥ (cellB U V *ᵥ w) := by
    rw [← hsq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hLx, hsq, inv_mul_eq_div, le_div_iff₀ hg]
  rw [← hwx] at hcs
  rcases hb.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact hxx
  · refine le_of_mul_le_mul_left ?_ hpos
    calc w ⬝ᵥ (cellB U V *ᵥ w) * (w ⬝ᵥ (cellB U V *ᵥ w) * g)
        = (w ⬝ᵥ (cellB U V *ᵥ w)) ^ 2 * g := by ring
      _ ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) * g := mul_le_mul_of_nonneg_right hcs hg.le
      _ = g * (w ⬝ᵥ w) * (x ⬝ᵥ x) := by ring
      _ ≤ w ⬝ᵥ (cellB U V *ᵥ w) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hgw hxx

/-- The thinned certificate of Section 5. Let `Z₀` be normal with residual `r = S + Z₀` on the initial
erasures `I`, and `Δ = -∑_{p ∈ I} (τ_p - θ) r_p L_p / (1 - θ)`. Then `Z₀ + Δ` is a certificate for the
retained erasures `{q ∈ I : τ_q = 1}`. The paper takes `θ ∈ (0, 1)` and `τ_p ∈ {0, 1}`; the identity needs
only `θ ≠ 1`. -/
theorem thinned_certificate (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g)
    (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀) (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1) :
    IsCertificate U V {q | q ∈ I ∧ τ q = 1}
      (Z₀ + tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) := by
  obtain ⟨-, hBL, hML⟩ := interpMap_spec U V hU hV I g hg hgap
  have hF : ∀ p ∈ I, normalProj U V (interpCol U V I p) = interpCol U V I p := by
    intro p _
    have h : cellVec (normalProj U V (interpCol U V I p)) = cellVec (interpCol U V I p) := by
      rw [← mulVec_cellB]
      funext c
      change (cellB U V * interpMap U V I) c p = interpMap U V I c p
      rw [hBL]
    ext i j
    exact congrFun h (i, j)
  have hδ : ∀ p ∈ I, ∀ q ∈ I, interpCol U V I p q.1 q.2 = if p = q then 1 else 0 := by
    intro p _ q hq
    have h := congrFun (congrFun hML q) p
    rw [cellMask, diagonal_mul, diagonal_apply] at h
    simp only [hq, ↓reduceIte, one_mul] at h
    change interpMap U V I q p = _
    rw [h]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [cert_normalProj_add, hZ₀, normalProj_tiltRepair U V I τ θ _ _ hF]
  · rintro q ⟨hq, ht⟩
    have h : tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I) q.1 q.2
        = -((τ q - θ) * (polarFactor U V + Z₀) q.1 q.2 / (1 - θ)) := by
      unfold tiltRepair
      rw [Matrix.neg_apply, Matrix.sum_apply, Finset.sum_eq_single q]
      · rw [Matrix.smul_apply, hδ q hq q hq]
        simp
      · intro p hp hpq
        rw [Matrix.smul_apply, hδ p hp q hq]
        simp [hpq]
      · intro h
        exact absurd hq h
    have hθ' : (1 - θ) ≠ 0 := sub_ne_zero.mpr hθ.symm
    rw [← add_assoc, Matrix.add_apply, h, ht, mul_div_cancel_left₀ _ hθ', add_neg_cancel]

/-- The norm step of Section 5: if the approximate certificate `Z₀` has `‖Z₀‖ ≤ c'` and the correction
has `‖Δ‖ < c - c'`, then `C < c` on the retained erasures. -/
theorem certNorm_lt_of_pilot (U V : Matrix N K ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (I : Finset (N × N)) (g : ℝ) (hg : 0 < g) (hgap : ErasureGap U V (↑I) g)
    (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀) (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1)
    (c c' : ℝ) (hc' : opNorm Z₀ ≤ c')
    (hΔ : opNorm (tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) < c - c') :
    certNorm U V {q | q ∈ I ∧ τ q = 1} < ENNReal.ofReal c := by
  rw [certNorm_lt_iff]
  refine ⟨_, thinned_certificate U V hU hV I g hg hgap Z₀ hZ₀ τ θ hθ, ?_⟩
  have htri : ∀ A B : Matrix N N ℝ, opNorm (A + B) ≤ opNorm A + opNorm B := by
    intro A B
    unfold opNorm
    rw [map_add]
    exact norm_add_le _ _
  refine (htri _ _).trans_lt ?_
  linarith

/-- The deterministic recovery mechanism of Theorem 1: an approximate certificate of norm at most `c'`
whose correction has norm below `1 - c'` gives unique recovery for every erased set inside the retained
erasures. The gap hypothesis holds for example in `erasureGap_exFrame_zero`. -/
theorem recovery_of_pilot (U V : Matrix N K ℝ) (σ : K → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (I : Finset (N × N)) (g : ℝ) (hg : 0 < g)
    (hgap : ErasureGap U V (↑I) g) (Z₀ : Matrix N N ℝ) (hZ₀ : normalProj U V Z₀ = Z₀)
    (τ : N × N → ℝ) (θ : ℝ) (hθ : θ ≠ 1) (c' : ℝ) (hc' : opNorm Z₀ ≤ c')
    (hΔ : opNorm (tiltRepair I τ θ (polarFactor U V + Z₀) (interpCol U V I)) < 1 - c')
    (E : Set (N × N)) (hE : E ⊆ {q | q ∈ I ∧ τ q = 1}) :
    IsUniqueCompletionMinimizer (lowRank U V σ) E := by
  have h1 := certNorm_lt_of_pilot U V hU hV I g hg hgap Z₀ hZ₀ τ θ hθ 1 c' hc' hΔ
  rw [ENNReal.ofReal_one] at h1
  exact unique_of_certNorm_lt_one U V σ hU hV hσ E g hg
    (fun H hH => hgap H fun i j hij => hH i j fun h => hij (hE h).1)
    ((certNorm_mono U V hE).trans_lt h1)

end Frames

end

end SICompletion

end
