module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PaperFormalization.Internal.Section6ReducedFluxSystem
public import PaperFormalization.Internal.Section6ReducedOddComparison
public import PaperFormalization.Internal.Section5SphereOneDim
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
public import PaperFormalization.Internal.Section5ScalarCalculusExponents
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Section 6: centred sphere decay of a homogeneous reduced solution in dimension one

In dimension one the sphere probability `S_r` is `½ δ_{r e₀} + ½ δ_{-r e₀}`, so the centred `L²(S_r)` norm of
`v` is `|v (r e₀) - v (-r e₀)| / 2`, the odd part. Its decay `(ρ / R) ^ min α 1` (with `α` of (alpha_new) at
`n = 2`) follows from the power-barrier comparison of `Section6ReducedOddComparison`. This replaces frozen
Lemma 5.2 (whose proof uses GT 8.11 and DYZ 6.2) in the two-dimensional recurrence; it is input-free.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5

/-- Centred `L²` norm for the two-point probability `½ δ_{x₁} + ½ δ_{x₂}`. -/
theorem section6_reduced_two_point_centered {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (x₁ x₂ : E) (f : E → ℝ) :
    eLpNorm (fun t => f t - average ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁ +
        (1 / 2 : ℝ≥0∞) • Measure.dirac x₂) f) 2
      ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂) =
      ENNReal.ofReal (|f x₁ - f x₂| / 2) := by
  set μ : Measure E := (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂ with hμ
  have hmass : μ Set.univ = 1 := by
    rw [hμ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
    simp only [smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have : IsProbabilityMeasure μ := ⟨hmass⟩
  have hint : ∀ y : E, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac y) := fun y =>
    (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  have havg : average μ f = (f x₁ + f x₂) / 2 := by
    rw [average_eq_integral, hμ, integral_add_measure (hint x₁) (hint x₂), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    ring
  rw [havg]
  have hae : ∀ᵐ t ∂μ, ‖f t - (f x₁ + f x₂) / 2‖ = ‖(fun _ : E => |f x₁ - f x₂| / 2) t‖ := by
    rw [hμ, ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_dirac_eq]
      refine Filter.eventually_pure.2 ?_
      show ‖f x₁ - (f x₁ + f x₂) / 2‖ = ‖|f x₁ - f x₂| / 2‖
      rw [show f x₁ - (f x₁ + f x₂) / 2 = (f x₁ - f x₂) / 2 by ring, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_div, abs_abs]
    · rw [ae_dirac_eq]
      refine Filter.eventually_pure.2 ?_
      show ‖f x₂ - (f x₁ + f x₂) / 2‖ = ‖|f x₁ - f x₂| / 2‖
      rw [show f x₂ - (f x₁ + f x₂) / 2 = -((f x₁ - f x₂) / 2) by ring, norm_neg, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_div, abs_abs]
  have hfμ : Integrable f μ := by
    rw [hμ]
    exact (hint x₁).add_measure (hint x₂)
  rw [eLpNorm_congr_norm_ae (f := fun t => f t - (f x₁ + f x₂) / 2)
      (hfμ.sub (integrable_const _)).aestronglyMeasurable
      aestronglyMeasurable_const hae, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ),
    measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]

/-- Two-dimensional replacement of frozen Lemma 5.2: centred sphere decay with rate `(ρ / R) ^ min α 1` for a
smooth representative of a homogeneous reduced solution on `B_{R₀} ⊂ ℝ^{n-1}`, `n = 2` (input-free). -/
theorem section6_reduced_odd_sphere_decay : ∀ (n : ℕ), n = 2 → ∀ (hd : 1 ≤ n - 1) (R₀ ε γ : ℝ)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
      ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
    ∀ u : ↥(Sobolev.h1_subspace B),
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
    ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
      ∀ (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R < R₀ →
        let α := (-((n : ℝ) - 1) +
          Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
        let μρ := section5SphereProbability (n - 1) hd ρ hρ
        let μR := section5SphereProbability (n - 1) hd R hR
        eLpNorm (fun t => v t - average μρ v) 2 μρ ≤
          ENNReal.ofReal ((ρ / R) ^ min α 1) * eLpNorm (fun t => v t - average μR v) 2 μR := by
  intro n hn
  subst hn
  intro hd R₀ ε γ hR₀ hε hγ B u hu
  have hX1 := section6_reduced_dim_one_flux_system R₀ ε γ hR₀ hε hγ u hu
  obtain ⟨U, H, hUs, hUeq, hsys⟩ := hX1
  refine ⟨U, hUs, hUeq, ?_⟩
  intro ρ R hρ hR hρR hRR₀ α μρ μR
  have hX2 := section5_exponents 2 le_rfl γ hγ
  obtain ⟨-, -, hαpos, hquad, -⟩ := hX2
  have hα : 0 < α := hαpos
  have hquad' : α ^ 2 + α = 2 * γ⁻¹ := by
    have h : α ^ 2 + (((2 : ℕ) : ℝ) - 1) * α = ((2 : ℕ) : ℝ) - 2 + 2 / γ := hquad
    norm_num at h
    rw [div_eq_mul_inv] at h
    linarith
  have ha0 : 0 < min α 1 := lt_min hα zero_lt_one
  have ha1 : min α 1 ≤ 1 := min_le_right _ _
  have haα : min α 1 ≤ α := min_le_left _ _
  have ham : min α 1 ^ 2 + min α 1 ≤ 2 * γ⁻¹ := by
    rw [← hquad']
    nlinarith
  have hodd := section6_reduced_odd_decay R₀ ε (2 * γ⁻¹) (min α 1) hε (by positivity) ha0 ha1 ham
    (fun s => U (section5_a01_line s)) (fun s => H (section5_a01_line s))
    (fun t ht => (hsys t ht).1) (fun t ht => (hsys t ht).2) ρ R hρ hρR hRR₀
  have hμρ : μρ = (1 / 2 : ℝ≥0∞) • Measure.dirac (section5_a01_line ρ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (section5_a01_line (-ρ)) := by
    rw [section6_reduced_line_eq_smul, section6_reduced_line_eq_smul]
    exact section5_sphere_one_dimensional ρ hρ
  have hμR : μR = (1 / 2 : ℝ≥0∞) • Measure.dirac (section5_a01_line R) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (section5_a01_line (-R)) := by
    rw [section6_reduced_line_eq_smul, section6_reduced_line_eq_smul]
    exact section5_sphere_one_dimensional R hR
  rw [hμρ, hμR, section6_reduced_two_point_centered, section6_reduced_two_point_centered,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hρ hR).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hodd
  linarith

end PaperFormalization.Internal

end
