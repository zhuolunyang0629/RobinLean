module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperFormalization.Internal.ODEComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Section 6: power-barrier decay of the odd part of a one-dimensional reduced solution

For the flux system `g' = (ε + t²)⁻¹ P`, `P' = m g` on `(-R₀, R₀)` (the one-dimensional homogeneous reduced
equation `((ε + t²) g')' = m g`, `m = 2 / γ`), the odd part `O t = g t - g (-t)` satisfies
`|O ρ| ≤ (ρ / R) ^ a |O R|` for `0 < ρ < R < R₀`, whenever `0 < a ≤ 1` and `a² + a ≤ m`
(barrier `r ^ a`, with zero initial value).
-/

set_option autoImplicit false

public section

open Set Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- Second derivative from a first-order `HasDerivAt` description on an open interval. -/
theorem section6_reduced_deriv_deriv_of_hasDerivAt {a b x F2 : ℝ} {F F1 : ℝ → ℝ} (hx : x ∈ Ioo a b)
    (hF : ∀ y ∈ Ioo a b, HasDerivAt F (F1 y) y) (hF1 : HasDerivAt F1 F2 x) :
    deriv (deriv F) x = F2 ∧ DifferentiableAt ℝ (deriv F) x := by
  have h : deriv F =ᶠ[𝓝 x] F1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (hF y hy).deriv
  exact ⟨(hF1.congr_of_eventuallyEq h).deriv, (hF1.congr_of_eventuallyEq h).differentiableAt⟩

/-- Derivative of `(ε + y²)⁻¹ * Q y`. -/
theorem section6_reduced_flux_quotient_hasDerivAt {ε x q₀ : ℝ} (hε : 0 < ε) {Q : ℝ → ℝ}
    (hQ : HasDerivAt Q q₀ x) :
    HasDerivAt (fun y => (ε + y ^ 2)⁻¹ * Q y)
      (-(2 * x) / (ε + x ^ 2) ^ 2 * Q x + (ε + x ^ 2)⁻¹ * q₀) x := by
  have hpos : ε + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hε (sq_nonneg x)).ne'
  have h1 : HasDerivAt (fun y : ℝ => ε + y ^ 2) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).const_add ε
    convert this using 1
    norm_num
  exact (h1.inv hpos).mul hQ

/-- Core comparison: a solution of the flux system `O' = Q / (ε + t²)`, `Q' = m O` on `(0, R)` with
`O 0 = 0` and `O R ≥ 0` satisfies `0 ≤ O ρ ≤ (ρ / R) ^ a * O R` on `[0, R]`, for the barrier exponent
`0 < a ≤ 1` with `a² + a ≤ m`. -/
theorem section6_reduced_odd_comparison_core (R ε m a : ℝ) (hR : 0 < R) (hε : 0 < ε) (hm : 0 < m)
    (ha : 0 < a) (ha1 : a ≤ 1) (ham : a ^ 2 + a ≤ m) (O Q : ℝ → ℝ)
    (hOc : ContinuousOn O (Icc 0 R)) (hO0 : O 0 = 0) (hOR : 0 ≤ O R)
    (hO : ∀ t ∈ Ioo 0 R, HasDerivAt O ((ε + t ^ 2)⁻¹ * Q t) t)
    (hQ : ∀ t ∈ Ioo 0 R, HasDerivAt Q (m * O t) t) :
    ∀ ρ ∈ Icc 0 R, 0 ≤ O ρ ∧ O ρ ≤ (ρ / R) ^ a * O R := by
  have hq (x : ℝ) : 0 < ε + x ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg x)
  have hcoef : ∀ x ∈ Ioo (0 : ℝ) R, 0 < m / (ε + x ^ 2) := fun x _ => div_pos hm (hq x)
  -- lower bound: maximum principle for `-O`
  have hd₁ : ∀ y ∈ Ioo 0 R, HasDerivAt (fun x => -O x) (-((ε + y ^ 2)⁻¹ * Q y)) y :=
    fun y hy => (hO y hy).neg
  have hlow : ∀ x ∈ Icc 0 R, -O x ≤ 0 := by
    refine nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg 0 R (fun x => -O x)
      (fun x => 2 * x / (ε + x ^ 2)) (fun x => m / (ε + x ^ 2)) hOc.neg
      (fun x hx => (hd₁ x hx).differentiableAt)
      (fun x hx => (section6_reduced_deriv_deriv_of_hasDerivAt hx hd₁
        (section6_reduced_flux_quotient_hasDerivAt hε (hQ x hx)).neg).2) hcoef ?_ (by simp [hO0])
      (by simpa using hOR)
    intro x hx
    rw [(section6_reduced_deriv_deriv_of_hasDerivAt hx hd₁
      (section6_reduced_flux_quotient_hasDerivAt hε (hQ x hx)).neg).1, (hd₁ x hx).deriv]
    have hqx := hq x
    field_simp
    ring_nf
    exact le_rfl
  -- upper bound: maximum principle for `O - k x ^ a`
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hk : 0 ≤ O R / R ^ a := div_nonneg hOR hRa.le
  have hd₂ : ∀ y ∈ Ioo 0 R, HasDerivAt (fun x => O x - O R / R ^ a * x ^ a)
      ((ε + y ^ 2)⁻¹ * Q y - O R / R ^ a * (a * y ^ (a - 1))) y :=
    fun y hy => (hO y hy).sub ((Real.hasDerivAt_rpow_const (Or.inl hy.1.ne')).const_mul _)
  have hd₂' : ∀ x ∈ Ioo 0 R, HasDerivAt
      (fun y => (ε + y ^ 2)⁻¹ * Q y - O R / R ^ a * (a * y ^ (a - 1)))
      ((-(2 * x) / (ε + x ^ 2) ^ 2 * Q x + (ε + x ^ 2)⁻¹ * (m * O x)) -
        O R / R ^ a * (a * ((a - 1) * x ^ (a - 1 - 1)))) x :=
    fun x hx => (section6_reduced_flux_quotient_hasDerivAt hε (hQ x hx)).sub
      (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul a).const_mul _)
  have hup : ∀ x ∈ Icc 0 R, O x - O R / R ^ a * x ^ a ≤ 0 := by
    refine nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg 0 R
      (fun x => O x - O R / R ^ a * x ^ a)
      (fun x => 2 * x / (ε + x ^ 2)) (fun x => m / (ε + x ^ 2))
      (hOc.sub (continuousOn_const.mul (continuousOn_id.rpow_const fun x _ => Or.inr ha.le)))
      (fun x hx => (hd₂ x hx).differentiableAt)
      (fun x hx => (section6_reduced_deriv_deriv_of_hasDerivAt hx hd₂ (hd₂' x hx)).2) hcoef ?_
      (by simp [hO0, Real.zero_rpow ha.ne'])
      (by rw [div_mul_cancel₀ _ hRa.ne', sub_self])
    intro x hx
    rw [(section6_reduced_deriv_deriv_of_hasDerivAt hx hd₂ (hd₂' x hx)).1, (hd₂ x hx).deriv]
    have hx0 : 0 < x := hx.1
    have e1 : x ^ (a - 1) = x ^ a / x := Real.rpow_sub_one hx0.ne' a
    have e2 : x ^ (a - 1 - 1) = x ^ a / x / x := by rw [Real.rpow_sub_one hx0.ne', e1]
    rw [e1, e2]
    have hqx := hq x
    have hX : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le a
    have key : -(2 * x) / (ε + x ^ 2) ^ 2 * Q x + (ε + x ^ 2)⁻¹ * (m * O x) -
          O R / R ^ a * (a * ((a - 1) * (x ^ a / x / x))) +
        2 * x / (ε + x ^ 2) * ((ε + x ^ 2)⁻¹ * Q x - O R / R ^ a * (a * (x ^ a / x))) -
        m / (ε + x ^ 2) * (O x - O R / R ^ a * x ^ a) =
        O R / R ^ a * x ^ a * (a * (1 - a) * ε + (m - a ^ 2 - a) * x ^ 2) /
          (x ^ 2 * (ε + x ^ 2)) := by
      field_simp
      ring
    rw [key]
    refine div_nonneg (mul_nonneg (mul_nonneg hk hX) (add_nonneg ?_ ?_)) (by positivity)
    · exact mul_nonneg (mul_nonneg ha.le (by linarith)) hε.le
    · exact mul_nonneg (by linarith) (sq_nonneg x)
  intro ρ hρ
  refine ⟨by linarith [hlow ρ hρ], ?_⟩
  have h := hup ρ hρ
  rw [Real.div_rpow hρ.1 hR.le]
  have : O R / R ^ a * ρ ^ a = ρ ^ a / R ^ a * O R := by ring
  linarith
/-- Odd-mode decay for the one-dimensional flux system. -/
theorem section6_reduced_odd_decay (R₀ ε m a : ℝ) (hε : 0 < ε) (hm : 0 < m)
    (ha : 0 < a) (ha1 : a ≤ 1) (ham : a ^ 2 + a ≤ m) (g P : ℝ → ℝ)
    (hg : ∀ t, |t| < R₀ → HasDerivAt g ((ε + t ^ 2)⁻¹ * P t) t)
    (hP : ∀ t, |t| < R₀ → HasDerivAt P (m * g t) t) :
    ∀ ρ R, 0 < ρ → ρ < R → R < R₀ →
      |g ρ - g (-ρ)| ≤ (ρ / R) ^ a * |g R - g (-R)| := by
  intro ρ R hρ hρR hRR₀
  have hR : 0 < R := hρ.trans hρR
  have hsys : ∀ t, |t| < R₀ →
      HasDerivAt (fun x => g x - g (-x)) ((ε + t ^ 2)⁻¹ * (P t + P (-t))) t ∧
      HasDerivAt (fun x => P x + P (-x)) (m * (g t - g (-t))) t := by
    intro t ht
    have ht' : |-t| < R₀ := by rwa [abs_neg]
    have h1 : HasDerivAt (fun x => g (-x)) ((ε + (-t) ^ 2)⁻¹ * P (-t) * (-1)) t :=
      (hg (-t) ht').comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun x => P (-x)) (m * g (-t) * (-1)) t :=
      (hP (-t) ht').comp t (hasDerivAt_neg t)
    refine ⟨((hg t ht).sub h1).congr_deriv ?_, ((hP t ht).add h2).congr_deriv ?_⟩
    · rw [neg_sq]
      ring
    · ring
  have hmem : ∀ x ∈ Icc 0 R, |x| < R₀ := fun x hx => by
    rw [abs_of_nonneg hx.1]
    exact lt_of_le_of_lt hx.2 hRR₀
  have hmemI : ∀ x ∈ Ioo 0 R, |x| < R₀ := fun x hx => hmem x (Ioo_subset_Icc_self hx)
  have hOc : ContinuousOn (fun x => g x - g (-x)) (Icc 0 R) := fun x hx =>
    (hsys x (hmem x hx)).1.continuousAt.continuousWithinAt
  have hρI : ρ ∈ Icc 0 R := ⟨hρ.le, hρR.le⟩
  by_cases hOR : 0 ≤ g R - g (-R)
  · have h := section6_reduced_odd_comparison_core R ε m a hR hε hm ha ha1 ham
      (fun x => g x - g (-x)) (fun x => P x + P (-x)) hOc (by simp) hOR
      (fun t ht => (hsys t (hmemI t ht)).1) (fun t ht => (hsys t (hmemI t ht)).2) ρ hρI
    rw [abs_of_nonneg h.1, abs_of_nonneg hOR]
    exact h.2
  · have hOR' : 0 ≤ -(g R - g (-R)) := by linarith
    have h := section6_reduced_odd_comparison_core R ε m a hR hε hm ha ha1 ham
      (fun x => -(g x - g (-x))) (fun x => -(P x + P (-x))) hOc.neg (by simp) hOR'
      (fun t ht => (hsys t (hmemI t ht)).1.neg.congr_deriv (by ring))
      (fun t ht => (hsys t (hmemI t ht)).2.neg.congr_deriv (by ring)) ρ hρI
    rw [abs_of_nonpos (by linarith [h.1]), abs_of_neg (by linarith)]
    exact h.2

end PaperFormalization.Internal

end
