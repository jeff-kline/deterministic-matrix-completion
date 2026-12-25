module

public import SICompletion.BranchLemmas

/-!
# The scalar functions (9), the identities (10) and the contraction (11)

`q = s²` with `s = 1 - k/n` is the fraction of the normal space at the actual rank (not its limit),
`ρ = 1 - q`, `p` is the erasure probability, and in the paper `u(z)` is the branch at zero of
`u = z (p + (1-p) ρ u)(1 + q u)`, with `λ = p + (1-p) ρ u` and `ℓ = λ / (p (1 - ρ u))`.
-/

@[expose] public section

namespace SICompletion

open Matrix

noncomputable section

/-- `λ = p + (1-p) ρ u` of (9). -/
def branchLam (p q : ℝ) (u : ℂ) : ℂ := p + (1 - p) * (1 - q) * u

/-- `ℓ = λ / (p (1 - ρ u))` of (9). -/
def branchEll (p q : ℝ) (u : ℂ) : ℂ := branchLam p q u / (p * (1 - (1 - q) * u))

/-- The fixed point equation `u = z (p + (1-p) ρ u)(1 + q u)` of (9). -/
def BranchEq (p q : ℝ) (z u : ℂ) : Prop := u = z * branchLam p q u * (1 + q * u)

/-- The scalar identities of (10), and `p (1-λ) ℓ = (1-p) λ` of Section 3.3. Besides `p ≠ 0` and
`1 - ρ u ≠ 0`, no nonvanishing assumption is needed. The matrix identity of (10) is `scalar_resolvent`. -/
theorem scalar_identities (p q ρ z u lam ℓ h : ℂ) (hρ : ρ = 1 - q)
    (hu : u = z * lam * (1 + q * u)) (hlam : lam = p + (1 - p) * ρ * u)
    (hℓ : ℓ = lam / (p * (1 - ρ * u))) (hh : h = ρ * (1 + q * u))
    (hp : p ≠ 0) (hden : 1 - ρ * u ≠ 0) :
    lam ≠ 0 ∧ ℓ ≠ 0 ∧ 1 - z * lam ≠ 0 ∧ 1 - p + p * ℓ ≠ 0 ∧ 1 - z * h ≠ 0 ∧
    lam = p * ℓ / (1 - p + p * ℓ) ∧
    ℓ = (1 - z * h)⁻¹ ∧
    h * (1 - p + p * ℓ) = ρ / (1 - z * lam) ∧
    p * (1 - lam) * ℓ = (1 - p) * lam := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      rw [h0, mul_zero, zero_mul] at hu
      exact hu
    rw [h0, hu0] at hlam
    exact hp (by linear_combination -hlam)
  have h1 : (1 - z * lam) * (1 + q * u) = 1 - ρ * u := by
    rw [hρ]; linear_combination hu
  have hz : 1 - z * lam ≠ 0 := fun h0 => hden (by rw [← h1, h0, zero_mul])
  have hpl : p * ℓ = lam / (1 - ρ * u) := by
    rw [hℓ, mul_div_assoc', mul_div_mul_left _ _ hp]
  have hm : 1 - p + p * ℓ = (1 - ρ * u)⁻¹ := by
    rw [hpl]
    apply eq_inv_of_mul_eq_one_left
    rw [add_mul, div_mul_cancel₀ _ hden, hlam]; ring
  have hh1 : 1 - z * h = p * (1 - ρ * u) / lam := by
    rw [eq_div_iff hlam0, hh]; linear_combination hlam + ρ * hu
  have hℓ0 : ℓ ≠ 0 := by
    rw [hℓ]; exact div_ne_zero hlam0 (mul_ne_zero hp hden)
  refine ⟨hlam0, hℓ0, hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact inv_ne_zero hden
  · rw [hh1]; exact div_ne_zero (mul_ne_zero hp hden) hlam0
  · rw [hm, hpl, div_inv_eq_mul, div_mul_cancel₀ _ hden]
  · rw [hh1, inv_div, hℓ]
  · rw [hm, hh, eq_div_iff hz, ← div_eq_mul_inv, div_mul_eq_mul_div, div_eq_iff hden]
    linear_combination ρ * h1
  · rw [mul_right_comm, hpl, div_mul_eq_mul_div, div_eq_iff hden]
    linear_combination (-lam) * hlam

/-- The matrix identity of (10) for an idempotent `H`: `f = λ (I - z λ H)⁻¹ = p ℓ [I + u (H - ρ I)]`. -/
theorem scalar_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H * H = H)
    (p q ρ z u lam ℓ : ℂ) (hρ : ρ = 1 - q)
    (hu : u = z * lam * (1 + q * u)) (hlam : lam = p + (1 - p) * ρ * u)
    (hℓ : ℓ = lam / (p * (1 - ρ * u))) (hp : p ≠ 0) (hden : 1 - ρ * u ≠ 0) :
    IsUnit (1 - (z * lam) • H) ∧
    lam • (1 - (z * lam) • H)⁻¹ = (p * ℓ) • (1 + u • (H - ρ • (1 : Matrix ι ι ℂ))) := by
  have hz : 1 - z * lam ≠ 0 :=
    (scalar_identities p q ρ z u lam ℓ (ρ * (1 + q * u)) hρ hu hlam hℓ rfl hp hden).2.2.1
  have hpl : p * ℓ = lam / (1 - ρ * u) := by
    rw [hℓ, mul_div_assoc', mul_div_mul_left _ _ hp]
  have hk1 : u / (1 - ρ * u) * (1 - z * lam) = z * lam := by
    rw [div_mul_eq_mul_div, div_eq_iff hden, hρ]
    linear_combination hu
  have hk2 : z * lam + z * lam * (u / (1 - ρ * u)) = u / (1 - ρ * u) := by
    linear_combination -hk1
  have hmul : (1 - (z * lam) • H) * (1 + (u / (1 - ρ * u)) • H) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hH, ← add_smul, hk2,
      add_sub_cancel_right]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul), ?_⟩
  have e : (1 : Matrix ι ι ℂ) + u • (H - ρ • 1) = (1 - ρ * u) • (1 + (u / (1 - ρ * u)) • H) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ u hden]
    module
  rw [Matrix.inv_eq_right_inv hmul, e, smul_smul, hpl, div_mul_cancel₀ _ hden]

/-- At `z = 1`: `u₁ = p / (q (1-p))` is a fixed point, and the distance of the left side of (11) from
one is `p (q-p) / (q (1-p)) > 0`. -/
theorem contraction_at_one (p q : ℝ) (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    p / (q * (1 - p))
        = (p + (1 - p) * (1 - q) * (p / (q * (1 - p)))) * (1 + q * (p / (q * (1 - p)))) ∧
    1 - (1 - p) * (1 + (p / (q * (1 - p))) ^ 2 * q * (1 - q)) = p * (q - p) / (q * (1 - p)) ∧
    0 < p * (q - p) / (q * (1 - p)) := by
  have hq0 : q ≠ 0 := (hp.trans hpq).ne'
  have h1p : 1 - p ≠ 0 := (by linarith : (0 : ℝ) < 1 - p).ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · exact div_pos (mul_pos hp (by linarith)) (mul_pos (hp.trans hpq) (by linarith))

/-- On a fixed disk of radius `R > 1` the equation (9) has a unique root `u` with `|u| ≤ r₀`, and this root
satisfies the contraction (11) and the bounds on the denominators and on `ℓ`, uniformly for `q` in a compact
subinterval of `(p, 1)`. The constants `R`, `δ₀` and `K` depend only on `p`, `q₀` and `q₁`; the radius `r₀`
that singles out the root may depend on `q`. That these roots form the analytic branch at zero is not
stated. -/
theorem uniform_branch (p q₀ q₁ : ℝ) (hp : 0 < p) (hpq : p < q₀) (h01 : q₀ ≤ q₁) (hq : q₁ < 1) :
    ∃ R δ₀ K : ℝ, 1 < R ∧ 0 < δ₀ ∧ ∀ q ∈ Set.Icc q₀ q₁, ∃ r₀ : ℝ,
      p / (q * (1 - p)) ≤ r₀ ∧ r₀ ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ R →
        (∃! u : ℂ, ‖u‖ ≤ r₀ ∧ BranchEq p q z u) ∧
        ∀ u : ℂ, ‖u‖ ≤ r₀ → BranchEq p q z u →
          (1 - p) * (1 + ‖u‖ ^ 2 * q * (1 - q)) ≤ 1 - δ₀ ∧
          δ₀ ≤ ‖1 - (1 - (q : ℂ)) * u‖ ∧
          δ₀ ≤ ‖branchLam p q u‖ ∧
          δ₀ ≤ ‖1 - z * branchLam p q u‖ ∧
          δ₀ ≤ ‖branchEll p q u‖ ∧ ‖branchEll p q u‖ ≤ K := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hq0 : 0 < q₀ := hp.trans hpq
  have h1q0 : 0 < 1 - q₀ := by linarith
  have h1q1 : 0 < 1 - q₁ := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = q₀ * (1 - p) / (p * (1 - q₀)) := ⟨_, rfl⟩
  have ht1 : 1 < t₀ := by
    rw [ht₀, lt_div_iff₀ (mul_pos hp h1q0)]; nlinarith only [hpq]
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 1 < s ∧ s ^ 2 < t₀ := by
    refine ⟨Real.sqrt ((1 + t₀) / 2), ?_, ?_⟩
    · rw [Real.lt_sqrt zero_le_one]; linarith
    · rw [Real.sq_sqrt (by linarith)]; linarith
  have hs0 : 0 < s := by linarith
  have hst : s < t₀ := by nlinarith only [hs1, hs2]
  have ht0 : 0 < t₀ := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = min (p * (1 - q₁) * (s - 1) * (t₀ - s) / s)
      (p * (1 - q₁) * (s - 1) ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    have hs' : 0 < s - 1 := by linarith
    exact lt_min (div_pos (mul_pos (mul_pos (mul_pos hp h1q1) hs') (by linarith)) hs0)
      (mul_pos (mul_pos hp h1q1) (pow_pos hs' 2))
  obtain ⟨M, hM⟩ : ∃ M, M = s * p / (q₀ * (1 - p)) := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ div_pos (mul_pos hs0 hp) (mul_pos hq0 h1p)
  obtain ⟨δ₁, hδ₁⟩ : ∃ x, x = p * (1 - s ^ 2 / t₀) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ x, x = 1 - s / t₀ := ⟨_, rfl⟩
  obtain ⟨δ₃, hδ₃⟩ : ∃ x, x = p / (1 + (1 + m) * (1 + M)) := ⟨_, rfl⟩
  obtain ⟨δ₄, hδ₄⟩ : ∃ x, x = δ₂ / (1 + M) := ⟨_, rfl⟩
  obtain ⟨δ₅, hδ₅⟩ : ∃ x, x = δ₃ / (p * (1 + M)) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by
    rw [hδ₁]
    exact mul_pos hp (sub_pos.mpr ((div_lt_one ht0).mpr hs2))
  have hδ₂0 : 0 < δ₂ := by
    rw [hδ₂]
    exact sub_pos.mpr ((div_lt_one ht0).mpr hst)
  have hden3 : 0 < 1 + (1 + m) * (1 + M) := by
    have := mul_pos (add_pos one_pos hm0) (add_pos one_pos hM0)
    linarith
  have hδ₃0 : 0 < δ₃ := hδ₃ ▸ div_pos hp hden3
  have hδ₄0 : 0 < δ₄ := hδ₄ ▸ div_pos hδ₂0 (by linarith)
  have hδ₅0 : 0 < δ₅ := hδ₅ ▸ div_pos hδ₃0 (mul_pos hp (by linarith))
  obtain ⟨δ, hδ⟩ : ∃ x, x = min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min hδ₁0 (lt_min hδ₂0 (lt_min hδ₃0 (lt_min hδ₄0 hδ₅0)))
  have d1 : δ ≤ δ₁ := hδ ▸ min_le_left _ _
  have d2 : δ ≤ δ₂ := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ₃ :=
    hδ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ δ₄ := hδ ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d5 : δ ≤ δ₅ := hδ ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨1 + m, δ, max M ((p + M) / (p * δ₂)), by linarith, hδ0, fun q hq => ?_⟩
  have hq0' : 0 < q := hq0.trans_le hq.1
  have hq1' : q < 1 := hq.2.trans_lt (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = s * p / (q * (1 - p)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ (div_pos (mul_pos hs0 hp) (mul_pos hq0' h1p)).le
  have hrM : r ≤ M := by
    rw [hr, hM]
    exact div_le_div_of_nonneg_left (mul_pos hs0 hp).le (mul_pos hq0 h1p)
      (mul_le_mul_of_nonneg_right hq.1 h1p.le)
  have ht : t₀ ≤ q * (1 - p) / (p * (1 - q)) :=
    ht₀ ▸ s_branch_ratio p q₀ q hp hp1 (by linarith) hq.1 hq1'
  obtain ⟨R1, R2, R3, R4⟩ :=
    s_branch_real p q q₁ s t₀ m r hp hp1 hq0' hq.2 (by linarith) hs1 hs2 ht hm hr
  refine ⟨r, ?_, hrM.trans (le_max_left _ _), fun z hz => ?_⟩
  · rw [hr]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hs1.le) (mul_pos hq0' h1p).le
  have h1q : 0 ≤ 1 - q := by linarith
  have hE : ∀ u : ℂ, BranchEq p q z u ↔ u = z * ((p : ℂ)
      + ((p * q + (1 - p) * (1 - q) : ℝ) : ℂ) * u
      + (((1 - p) * (1 - q) * q : ℝ) : ℂ) * u ^ 2) := by
    intro u
    unfold BranchEq branchLam
    constructor <;> intro h <;> refine h.trans ?_ <;> push_cast <;> ring
  refine ⟨?_, fun u hu heq => ?_⟩
  · simp only [hE]
    exact s_quad_fixed p _ _ (1 + m) r hp.le
      (add_nonneg (mul_nonneg hp.le hq0'.le) (mul_nonneg h1p.le h1q))
      (mul_nonneg (mul_nonneg h1p.le h1q) hq0'.le) hr0 R1 R2 z hz
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have huM : ‖u‖ ≤ M := hu.trans hrM
  have hw : ‖(1 - (q : ℂ)) * u‖ = (1 - q) * ‖u‖ := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, hn _ h1q]
  have hwu : (1 - q) * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg u) (by linarith)
  have h2 : δ₂ ≤ ‖1 - (1 - (q : ℂ)) * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((1 - (q : ℂ)) * u)
    rw [norm_one, hw] at h
    have h' := (mul_le_mul_of_nonneg_left hu h1q).trans R4
    linarith
  have h2' : ‖1 - (1 - (q : ℂ)) * u‖ ≤ 1 + M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, hw]
    linarith
  have hqu : ‖1 + (q : ℂ) * u‖ ≤ 1 + M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, hn q hq0'.le]
    have := mul_le_of_le_one_left (norm_nonneg u) hq1'.le
    linarith
  have hlw : ‖((1 - (p : ℂ)) * (1 - (q : ℂ))) * u‖ ≤ ‖u‖ := by
    have e : (1 - (p : ℂ)) * (1 - (q : ℂ)) = (((1 - p) * (1 - q) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, norm_mul, hn _ (mul_nonneg h1p.le h1q)]
    refine mul_le_of_le_one_left (norm_nonneg u) ?_
    exact (mul_le_of_le_one_left h1q (by linarith)).trans (by linarith)
  have hlam_up : ‖branchLam p q u‖ ≤ p + M := by
    unfold branchLam
    refine (norm_add_le _ _).trans ?_
    rw [hn p hp.le]
    linarith
  have hlam_low : p ≤ ‖branchLam p q u‖ + ‖u‖ := by
    have e : (p : ℂ) = branchLam p q u - ((1 - (p : ℂ)) * (1 - (q : ℂ))) * u := by
      unfold branchLam; ring
    have h := norm_sub_le (branchLam p q u) (((1 - (p : ℂ)) * (1 - (q : ℂ))) * u)
    rw [← e, hn p hp.le] at h
    linarith
  have h3 : δ₃ ≤ ‖branchLam p q u‖ := by
    have h : ‖u‖ ≤ (1 + m) * ‖branchLam p q u‖ * (1 + M) := by
      calc ‖u‖ = ‖z * branchLam p q u * (1 + q * u)‖ := congrArg norm heq
        _ = ‖z‖ * ‖branchLam p q u‖ * ‖1 + (q : ℂ) * u‖ := by rw [norm_mul, norm_mul]
        _ ≤ (1 + m) * ‖branchLam p q u‖ * (1 + M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) hqu (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))
    rw [hδ₃, div_le_iff₀ hden3]
    linarith only [hlam_low, h]
  have h4 : δ₄ ≤ ‖1 - z * branchLam p q u‖ := by
    have e : (1 - z * branchLam p q u) * (1 + q * u) = 1 - (1 - (q : ℂ)) * u := by
      unfold BranchEq at heq
      linear_combination heq
    rw [hδ₄, div_le_iff₀ (by linarith)]
    refine h2.trans ?_
    rw [← e, norm_mul]
    exact mul_le_mul_of_nonneg_left hqu (norm_nonneg _)
  have hnpos : 0 < ‖1 - (1 - (q : ℂ)) * u‖ := hδ₂0.trans_le h2
  have hell : ‖branchEll p q u‖
      = ‖branchLam p q u‖ / (p * ‖1 - (1 - (q : ℂ)) * u‖) := by
    unfold branchEll
    rw [norm_div, norm_mul, hn p hp.le]
  refine ⟨?_, d2.trans h2, d3.trans h3, d4.trans h4, ?_, ?_⟩
  · have h : (1 - p) * (1 + ‖u‖ ^ 2 * q * (1 - q)) ≤ (1 - p) * (1 + r ^ 2 * q * (1 - q)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h1p.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg u) hu 2) hq0'.le) h1q
    rw [← hδ₁] at R3
    linarith
  · rw [hell]
    refine d5.trans ?_
    rw [hδ₅]
    exact div_le_div₀ (norm_nonneg _) h3 (mul_pos hp hnpos)
      (mul_le_mul_of_nonneg_left h2' hp.le)
  · rw [hell]
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_div₀ (by linarith) hlam_up (mul_pos hp hδ₂0)
      (mul_le_mul_of_nonneg_left h2 hp.le)

end

end SICompletion

end
