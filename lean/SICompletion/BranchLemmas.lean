module

public import SICompletion.Basic

/-!
# Real inequalities for the branch of (9)

The estimates behind `uniform_branch`, and the fixed point of a quadratic map with nonnegative
coefficients on a closed disk.
-/

@[expose] public section

namespace SICompletion

open Metric

/-- The ratio `q (1-p) / (p (1-q))` of the two fixed points at radius one increases with `q`. -/
theorem s_branch_ratio (p q₀ q : ℝ) (hp : 0 < p) (hp1 : p < 1) (h0 : q₀ < 1) (hq : q₀ ≤ q)
    (hq1 : q < 1) : q₀ * (1 - p) / (p * (1 - q₀)) ≤ q * (1 - p) / (p * (1 - q)) := by
  rw [div_le_div_iff₀ (mul_pos hp (by linarith)) (mul_pos hp (by linarith))]
  nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hp1.le)) (sub_nonneg.mpr hq)]

/-- The real inequalities at the radius `r = s p / (q (1-p))`. -/
theorem s_branch_real (p q q₁ s t₀ m r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hqq : q ≤ q₁) (hq1 : q₁ < 1) (hs : 1 < s) (hs2 : s ^ 2 < t₀)
    (ht : t₀ ≤ q * (1 - p) / (p * (1 - q)))
    (hm : m = min (p * (1 - q₁) * (s - 1) * (t₀ - s) / s) (p * (1 - q₁) * (s - 1) ^ 2))
    (hr : r = s * p / (q * (1 - p))) :
    (1 + m) * (p + (p * q + (1 - p) * (1 - q)) * r + (1 - p) * (1 - q) * q * r ^ 2) ≤ r ∧
    (1 + m) * (p * q + (1 - p) * (1 - q) + 2 * ((1 - p) * (1 - q) * q) * r) < 1 ∧
    (1 - p) * (1 + r ^ 2 * q * (1 - q)) ≤ 1 - p * (1 - s ^ 2 / t₀) ∧
    (1 - q) * r ≤ s / t₀ := by
  obtain ⟨t, htd⟩ : ∃ t, t = q * (1 - p) / (p * (1 - q)) := ⟨_, rfl⟩
  rw [← htd] at ht
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h1q1 : 0 < 1 - q₁ := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hsq : s < s ^ 2 := lt_self_pow₀ hs one_lt_two
  have ht0 : 0 < t₀ := by linarith
  have htpos : 0 < t := by linarith
  have hr0 : 0 < r := by
    rw [hr]; exact div_pos (mul_pos hs0 hp) (mul_pos hq0 h1p)
  have hqne : q ≠ 0 := hq0.ne'
  have hpne : p ≠ 0 := hp.ne'
  have hsne : s ≠ 0 := hs0.ne'
  have h1qne : 1 - q ≠ 0 := h1q.ne'
  have h1pne : 1 - p ≠ 0 := h1p.ne'
  have e1 : r - (p + (p * q + (1 - p) * (1 - q)) * r + (1 - p) * (1 - q) * q * r ^ 2)
      = r * (p * (1 - q) * (s - 1) * (t - s) / s) := by
    rw [hr, htd]; field_simp; ring
  have e2 : 1 - (p * q + (1 - p) * (1 - q) + 2 * ((1 - p) * (1 - q) * q) * r)
      = p * (1 - q) * (1 + t - 2 * s) := by
    rw [hr, htd]; field_simp; ring
  have e3 : (1 - p) * q * (1 - q) * r ^ 2 = p * s ^ 2 / t := by
    rw [hr, htd]; field_simp
  have e4 : (1 - q) * r = s / t := by
    rw [hr, htd]; field_simp
  have hle : p * (1 - q₁) ≤ p * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hm1 : m ≤ p * (1 - q) * (s - 1) * (t - s) / s := by
    rw [hm]
    refine (min_le_left _ _).trans (div_le_div_of_nonneg_right ?_ hs0.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hle hs1.le) (by linarith) (by linarith)
      (mul_nonneg (mul_nonneg hp.le h1q.le) hs1.le)
  have hm2 : m ≤ p * (1 - q) * (1 + t - 2 * s) := by
    rw [hm]
    refine (min_le_right _ _).trans ?_
    exact mul_le_mul hle (by nlinarith only [hs2, ht]) (sq_nonneg _) (mul_nonneg hp.le h1q.le)
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact le_min
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.le h1q1.le) hs1.le) (by linarith)) hs0.le)
      (mul_nonneg (mul_nonneg hp.le h1q1.le) (sq_nonneg _))
  have hγ : 0 < p * (1 - q) * (1 + t - 2 * s) :=
    mul_pos (mul_pos hp h1q) (by nlinarith only [pow_pos hs1 2, hs2, ht])
  have hb0 : 0 ≤ p * q + (1 - p) * (1 - q) :=
    add_nonneg (mul_nonneg hp.le hq0.le) (mul_nonneg h1p.le h1q.le)
  have hc0 : 0 ≤ (1 - p) * (1 - q) * q := mul_nonneg (mul_nonneg h1p.le h1q.le) hq0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf : p + (p * q + (1 - p) * (1 - q)) * r + (1 - p) * (1 - q) * q * r ^ 2
        ≤ r * (1 - m) := by
      rw [mul_sub, mul_one]
      linarith only [e1, mul_le_mul_of_nonneg_left hm1 hr0.le]
    refine (mul_le_mul_of_nonneg_left hf (by linarith)).trans ?_
    nlinarith only [mul_nonneg hr0.le (sq_nonneg m)]
  · have hk : 0 ≤ p * q + (1 - p) * (1 - q) + 2 * ((1 - p) * (1 - q) * q) * r :=
      add_nonneg hb0 (mul_nonneg (mul_nonneg zero_le_two hc0) hr0.le)
    have hk' : p * q + (1 - p) * (1 - q) + 2 * ((1 - p) * (1 - q) * q) * r
        = 1 - p * (1 - q) * (1 + t - 2 * s) := by linarith
    rw [hk'] at hk ⊢
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm2) hk).trans_lt ?_
    generalize p * (1 - q) * (1 + t - 2 * s) = γ at hγ ⊢
    have e : (1 + γ) * (1 - γ) = 1 - γ * γ := by ring
    rw [e]
    exact sub_lt_self 1 (mul_pos hγ hγ)
  · have h : p * s ^ 2 / t ≤ p * s ^ 2 / t₀ :=
      div_le_div_of_nonneg_left (mul_nonneg hp.le (sq_nonneg s)) ht0 ht
    have h' : p * s ^ 2 / t₀ = p * (s ^ 2 / t₀) := mul_div_assoc _ _ _
    have e5 : (1 - p) * (1 + r ^ 2 * q * (1 - q))
        = 1 - p + (1 - p) * q * (1 - q) * r ^ 2 := by ring
    rw [e5, e3]
    linarith only [h, h']
  · rw [e4]
    exact div_le_div_of_nonneg_left hs0.le ht0 ht

/-- A quadratic map with nonnegative coefficients, scaled by `z`, has exactly one fixed point in a
closed disk which it maps into itself and on which it contracts. -/
theorem s_quad_fixed (p b c R r : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h1 : R * (p + b * r + c * r ^ 2) ≤ r) (h2 : R * (b + 2 * c * r) < 1) (z : ℂ)
    (hz : ‖z‖ ≤ R) : ∃! u : ℂ, ‖u‖ ≤ r ∧ u = z * (p + b * u + c * u ^ 2) := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun u => z * (p + b * u + c * u ^ 2) := ⟨_, rfl⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hmaps : ∀ u : ℂ, ‖u‖ ≤ r → ‖f u‖ ≤ r := by
    intro u hu
    have h : ‖(p : ℂ) + b * u + c * u ^ 2‖ ≤ p + b * r + c * r ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hn p hp).le ?_)) ?_)
      · rw [norm_mul, hn b hb]
        exact mul_le_mul_of_nonneg_left hu hb
      · rw [norm_mul, norm_pow, hn c hc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 2) hc
    rw [hf]
    change ‖z * (p + b * u + c * u ^ 2)‖ ≤ r
    rw [norm_mul]
    exact (mul_le_mul hz h (norm_nonneg _) hR).trans h1
  have hlip : ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ R * (b + 2 * c * r) * ‖u - v‖ := by
    intro u v hu hv
    have e : f u - f v = z * ((b + c * (u + v)) * (u - v)) := by
      rw [hf]; ring
    have h : ‖(b : ℂ) + c * (u + v)‖ ≤ b + 2 * c * r := by
      refine (norm_add_le _ _).trans (add_le_add (hn b hb).le ?_)
      rw [norm_mul, hn c hc]
      have huv : ‖u + v‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left huv hc).trans_eq (by ring)
    rw [e, norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul hz (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR
  have hL0 : 0 ≤ R * (b + 2 * c * r) :=
    mul_nonneg hR (add_nonneg hb (mul_nonneg (mul_nonneg zero_le_two hc) hr))
  have hsf : Set.MapsTo f (closedBall 0 r) (closedBall 0 r) := fun u hu =>
    mem_closedBall_zero_iff.mpr (hmaps u (mem_closedBall_zero_iff.mp hu))
  have hcon : ContractingWith (R * (b + 2 * c * r)).toNNReal
      (hsf.restrict f (closedBall 0 r) (closedBall 0 r)) := by
    refine ⟨Real.toNNReal_lt_one.mpr h2, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]
    exact hlip u v (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv)
  obtain ⟨y, hy, hfy, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hsf
    (mem_closedBall_self hr) (edist_ne_top _ _)
  have hy' : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
  have hfy' : f y = y := hfy
  refine ⟨y, ⟨hy', ?_⟩, ?_⟩
  · conv_lhs => rw [← hfy', hf]
  · rintro v ⟨hv, hve⟩
    have hfv : f v = v := by rw [hf]; exact hve.symm
    have h := hlip v y hv hy'
    rw [hfv, hfy'] at h
    have h0 : ‖v - y‖ = 0 := by nlinarith [norm_nonneg (v - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end SICompletion

end
