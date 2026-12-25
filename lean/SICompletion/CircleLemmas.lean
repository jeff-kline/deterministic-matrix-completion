module

public import SICompletion.Resolvent

/-!
# Coefficients of vector-valued functions on a circle

Cauchy's estimate for a power series with values in a Banach space, applied to a matrix square root of
the averaged second moment, and the norm bounds for the series terms `B M (H M)^j`.
-/

@[expose] public section

namespace SICompletion

open Matrix Metric
open scoped Matrix.Norms.L2Operator Kronecker

/-- Cauchy's estimate for the coefficients of a series which converges on a disk of radius `r > R`. -/
theorem s_cauchy_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : ℕ → E) (Φ : ℂ → E) (r R C : ℝ) (hR : 0 < R) (hRr : R < r)
    (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => z ^ k • a k) (Φ z))
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖Φ z‖ ≤ C) (j : ℕ) : R ^ j * ‖a j‖ ≤ C := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (R + r) / 2 := ⟨_, rfl⟩
  have hRρ : R < ρ := by linarith
  have hρr : ρ < r := by linarith
  have hρ0 : 0 < ρ := hR.trans hRρ
  let P : FormalMultilinearSeries ℂ ℂ E := fun k =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (a k)
  have hP : ∀ (n : ℕ) (y : ℂ), P n (fun _ => y) = y ^ n • a n := by
    intro n y
    change (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n) : (Fin n → ℂ) → E) (fun _ => y) = _
    rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h : HasFPowerSeriesOnBall Φ P 0 (ENNReal.ofReal ρ) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hρ0, ?_⟩
    · have hz : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      have ht := (hsum ρ (hz.trans_lt hρr)).summable.tendsto_atTop_zero.norm
      rw [norm_zero] at ht
      refine P.le_radius_of_tendsto (r := ρ.toNNReal) (l := 0) (ht.congr fun n => ?_)
      have hPn : ‖P n‖ = ‖a n‖ := ContinuousMultilinearMap.norm_mkPiRing _
      rw [norm_smul, norm_pow, hz, Real.coe_toNNReal ρ hρ0.le, hPn, mul_comm]
    · intro y hy
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
      rw [zero_add]
      exact (hsum y (hy.trans hρr)).congr_fun fun n => hP n y
  have hd : DiffContOnCl ℂ Φ (ball 0 R) :=
    h.differentiableOn.diffContOnCl_ball (by
      rw [Metric.eball_ofReal]; exact closedBall_subset_ball hRρ)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := C) j hR hd
    (fun z hz => hC z (mem_sphere_zero_iff_norm.mp hz))
  have hf := h.factorial_smul 1 j
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hf, hP, one_pow, one_smul,
    ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast,
    le_div_iff₀ (pow_pos hR j)] at hc
  have hj : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
  exact le_of_mul_le_mul_left (by linarith) hj

/-- A Hermitian idempotent has norm at most one. -/
theorem s_norm_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hs : Bᴴ = B)
    (hB : B * B = B) : ‖B‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [hs, hB] at h
  by_contra hc
  have h1 : 1 < ‖B‖ := not_le.mp hc
  nlinarith

/-- `P ⊗ Q`, for real symmetric idempotents, is a complex Hermitian idempotent. -/
theorem s_kron_proj {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (hPs : Pᵀ = P) (hP : P * P = P) (hQs : Qᵀ = Q) (hQ : Q * Q = Q) :
    ((P ⊗ₖ Q).map Complex.ofReal)ᴴ = (P ⊗ₖ Q).map Complex.ofReal ∧
    (P ⊗ₖ Q).map Complex.ofReal * (P ⊗ₖ Q).map Complex.ofReal = (P ⊗ₖ Q).map Complex.ofReal := by
  constructor
  · have h : (P ⊗ₖ Q)ᵀ = P ⊗ₖ Q := by
      change (Matrix.kroneckerMap (· * ·) P Q)ᵀ = Matrix.kroneckerMap (· * ·) P Q
      rw [← Matrix.kroneckerMap_transpose, hPs, hQs]
    ext x y
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun h x) y)
  · rw [show Complex.ofReal = ⇑Complex.ofRealHom from rfl, ← Matrix.map_mul,
      ← Matrix.mul_kronecker_mul, hP, hQ]

/-- The mask has norm at most one. -/
theorem s_norm_mask_le {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) : ‖mask J‖ ≤ 1 := by
  rw [mask, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split_ifs <;> simp

/-- `‖T_j D T_j*‖ ≤ ‖d‖` when `B` and `H` are contractions. -/
theorem s_norm_term_le {ι : Type*} [Fintype ι] [DecidableEq ι] (B H : Matrix ι ι ℂ)
    (hB : ‖B‖ ≤ 1) (hH : ‖H‖ ≤ 1) (J : Finset ι) (j : ℕ) (d : ι → ℝ) :
    ‖B * mask J * (H * mask J) ^ j * cdiag d * (B * mask J * (H * mask J) ^ j)ᴴ‖ ≤ ‖d‖ := by
  have mul1 : ∀ X Y : Matrix ι ι ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖X * Y‖ ≤ 1 := fun X Y hX hY =>
    (norm_mul_le X Y).trans
      ((mul_le_mul hX hY (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [norm_one]
  have hpow : ∀ k : ℕ, ‖(H * mask J) ^ k‖ ≤ 1 := by
    intro k
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih =>
      rw [pow_succ]
      exact mul1 _ _ ih (mul1 _ _ hH (s_norm_mask_le J))
  have hT : ‖B * mask J * (H * mask J) ^ j‖ ≤ 1 :=
    mul1 _ _ (mul1 _ _ hB (s_norm_mask_le J)) (hpow j)
  have hD : ‖cdiag d‖ ≤ ‖d‖ := by
    rw [cdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg d)]
    intro i
    rw [Complex.norm_real]
    exact norm_le_pi_norm d i
  have hTs : ‖(B * mask J * (H * mask J) ^ j)ᴴ‖ ≤ 1 :=
    (Matrix.l2_opNorm_conjTranspose _).trans_le hT
  refine (norm_mul_le _ _).trans ?_
  have h2 : ‖B * mask J * (H * mask J) ^ j * cdiag d‖ ≤ ‖d‖ :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hT hD (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (mul_le_mul h2 hTs (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

/-- The series `B F(z) = ∑ z^m T_m` on the gap. -/
theorem s_hasSum_resF {ι : Type*} [Fintype ι] [DecidableEq ι] (B H : Matrix ι ι ℂ) (g : ℝ) (z : ℂ)
    (J : Finset ι) (hgap : HasGap H g J) (hz : ‖z‖ * (1 - g) < 1) :
    HasSum (fun m => z ^ m • (B * mask J * (H * mask J) ^ m)) (B * resF H z J) := by
  have hMM : mask J * mask J = mask J := by
    unfold mask
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hk : ∀ m : ℕ, mask J * (H * mask J) ^ m = (mask J * H * mask J) ^ m * mask J := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ]
      simp only [mul_assoc, hMM]
  have hX : ‖z • (mask J * H * mask J)‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hgap (norm_nonneg z)).trans_lt hz
  have hs := hasSum_geom_series_inverse _ hX
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hs
  have hu1 : IsUnit (1 - z • (mask J * H * mask J)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hX)
  have hu2 : IsUnit (1 - z • (H * mask J)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_of_gap H g z J hgap hz J (Finset.Subset.refl J))
  have h1 : (1 - z • (mask J * H * mask J)) * mask J = mask J * (1 - z • (H * mask J)) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc, hMM]
  have h2 : (1 - z • (mask J * H * mask J))⁻¹ * mask J = resF H z J := by
    unfold resF resA
    calc (1 - z • (mask J * H * mask J))⁻¹ * mask J
        = (1 - z • (mask J * H * mask J))⁻¹
            * (mask J * ((1 - z • (H * mask J)) * (1 - z • (H * mask J))⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hu2, mul_one]
      _ = (1 - z • (mask J * H * mask J))⁻¹ * ((1 - z • (mask J * H * mask J)) * mask J)
            * (1 - z • (H * mask J))⁻¹ := by
          rw [h1]; simp only [mul_assoc]
      _ = mask J * (1 - z • (H * mask J))⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu1]
  have hfin := (hs.mul_left B).mul_right (mask J)
  rw [mul_assoc B, h2] at hfin
  refine hfin.congr_fun fun m => ?_
  rw [smul_pow, mul_smul_comm, smul_mul_assoc, mul_assoc B ((mask J * H * mask J) ^ m), ← hk,
    ← mul_assoc]

/-- The averaged `A D A*`, traced along `e`, is `V V*` for the matrix `V` of weighted entries of `A`. -/
theorem s_gram {ι n κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : n → κ → ι)
    (G : Finset (Finset ι)) (w : Finset ι → ℝ) (hw : ∀ J ∈ G, 0 ≤ w J) (d : ι → ℝ)
    (hd : ∀ x, 0 ≤ d x) (A : Finset ι → Matrix ι ι ℂ) :
    let V : Matrix n (Finset ι × κ × ι) ℂ := Matrix.of fun a α =>
      if α.1 ∈ G then (Real.sqrt (w α.1 * d α.2.2) : ℂ) * A α.1 (e a α.2.1) α.2.2 else 0
    V * Vᴴ = Matrix.of fun a b =>
      ∑ k, (∑ J ∈ G, w J • (A J * cdiag d * (A J)ᴴ)) (e a k) (e b k) := by
  intro V
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [V, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine (Finset.sum_subset (Finset.subset_univ G) fun J _ hJ => ?_).symm.trans
    (Finset.sum_congr rfl fun J hJ => ?_)
  · simp [hJ]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hJ, ↓reduceIte, cdiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hs : ((Real.sqrt (w J * d c) : ℝ) : ℂ) ^ 2 = (w J : ℂ) * (d c : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg (hw J hJ) (hd c)), Complex.ofReal_mul]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.real_smul]
    linear_combination (A J (e a k) c * (starRingEnd ℂ) (A J (e b k) c)) * hs

/-- Coefficient extraction on the circle for a partial trace along `e`. -/
theorem s_coeff {ι n κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (e : n → κ → ι) (B H : Matrix ι ι ℂ) (g R C : ℝ)
    (G : Finset (Finset ι)) (w : Finset ι → ℝ) (hw : ∀ J ∈ G, 0 ≤ w J)
    (hgap : ∀ J ∈ G, HasGap H g J) (hR : 0 < R) (hRg : R * (1 - g) < 1) (d : ι → ℝ)
    (hd : ∀ x, 0 ≤ d x)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖Matrix.of fun a b =>
      ∑ k, (∑ J ∈ G, w J • (B * secY H z J d * Bᴴ)) (e a k) (e b k)‖ ≤ C) (j : ℕ) :
    R ^ (2 * j) * ‖Matrix.of fun a b => ∑ k, (∑ J ∈ G, w J •
      (B * mask J * (H * mask J) ^ j * cdiag d * (B * mask J * (H * mask J) ^ j)ᴴ))
        (e a k) (e b k)‖ ≤ C := by
  let V : (Finset ι → Matrix ι ι ℂ) → Matrix n (Finset ι × κ × ι) ℂ := fun A =>
    Matrix.of fun a α =>
      if α.1 ∈ G then (Real.sqrt (w α.1 * d α.2.2) : ℂ) * A α.1 (e a α.2.1) α.2.2 else 0
  have hnorm : ∀ A : Finset ι → Matrix ι ι ℂ, ‖Matrix.of fun a b =>
      ∑ k, (∑ J ∈ G, w J • (A J * cdiag d * (A J)ᴴ)) (e a k) (e b k)‖ = ‖V A‖ ^ 2 := by
    intro A
    have hg : V A * (V A)ᴴ = Matrix.of fun a b =>
        ∑ k, (∑ J ∈ G, w J • (A J * cdiag d * (A J)ᴴ)) (e a k) (e b k) :=
      s_gram e G w hw d hd A
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (V A)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, hg] at h
    rw [h, sq]
  have hY : ∀ (z : ℂ) (J : Finset ι), B * secY H z J d * Bᴴ
      = B * resF H z J * cdiag d * (B * resF H z J)ᴴ := by
    intro z J
    simp only [secY, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC R (by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]))
  have hW : ∀ z : ℂ, ‖z‖ = R → ‖V fun J => B * resF H z J‖ ≤ Real.sqrt C := by
    intro z hz
    have h := hC z hz
    simp only [hY] at h
    rw [hnorm fun J => B * resF H z J] at h
    exact (Real.le_sqrt (norm_nonneg _) hC0).mpr h
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = max (1 - g) 0 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := hγ ▸ le_max_right _ _
  have hγg : 1 - g ≤ γ := hγ ▸ le_max_left _ _
  have hRγ : R * γ < 1 := by
    rcases max_cases (1 - g) 0 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hγ, h]; exact hRg
    · rw [hγ, h, mul_zero]; exact one_pos
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - R * γ) / (2 * (γ + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ div_pos (by linarith) (by linarith)
  have hηe : η * (2 * (γ + 1)) = 1 - R * γ := by
    rw [hη, div_mul_cancel₀]
    exact (by linarith : (0 : ℝ) < 2 * (γ + 1)).ne'
  have hrγ : (R + η) * γ < 1 := by nlinarith [mul_nonneg hη0.le hγ0]
  have hsum : ∀ z : ℂ, ‖z‖ < R + η →
      HasSum (fun m => z ^ m • V fun J => B * mask J * (H * mask J) ^ m)
        (V fun J => B * resF H z J) := by
    intro z hz
    have hz1 : ‖z‖ * (1 - g) < 1 :=
      (mul_le_mul_of_nonneg_left hγg (norm_nonneg z)).trans_lt
        ((mul_le_mul_of_nonneg_right hz.le hγ0).trans_lt hrγ)
    refine Pi.hasSum.2 fun x => Pi.hasSum.2 fun α => ?_
    change HasSum (fun m => z ^ m * (if α.1 ∈ G then (Real.sqrt (w α.1 * d α.2.2) : ℂ)
        * (B * mask α.1 * (H * mask α.1) ^ m) (e x α.2.1) α.2.2 else 0))
      (if α.1 ∈ G then (Real.sqrt (w α.1 * d α.2.2) : ℂ)
        * (B * resF H z α.1) (e x α.2.1) α.2.2 else 0)
    by_cases hJ : α.1 ∈ G
    · simp only [hJ, ↓reduceIte]
      have h := Pi.hasSum.1 (Pi.hasSum.1 (s_hasSum_resF B H g z α.1 (hgap _ hJ) hz1)
        (e x α.2.1)) α.2.2
      refine (h.mul_left _).congr_fun fun m => ?_
      change _ = _ * (z ^ m * (B * mask α.1 * (H * mask α.1) ^ m) (e x α.2.1) α.2.2)
      ring
    · simp only [hJ, ↓reduceIte, mul_zero]
      exact hasSum_zero
  have : CompleteSpace (Matrix n (Finset ι × κ × ι) ℂ) := FiniteDimensional.completeSpace ℂ _
  have main := s_cauchy_coeff (fun m => V fun J => B * mask J * (H * mask J) ^ m)
    (fun z => V fun J => B * resF H z J) (R + η) R (Real.sqrt C) hR (by linarith) hsum hW j
  rw [hnorm fun J => B * mask J * (H * mask J) ^ j, pow_mul', ← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _)) main 2).trans_eq
    (Real.sq_sqrt hC0)

end SICompletion

end
