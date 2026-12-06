module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The homogeneous Section 5 operator in GT 8.11 coordinates

On `B = ball 0 R` the reduced homogeneous equation has principal coefficients
`a^{ij}(t) = (ε + ‖t‖²) δ_{ij}`, no first-order terms and zeroth-order term
`z = -2/γ`. This file records their smoothness, ellipticity with `λ = ε`, the
Frobenius bound `Λ = d (ε + R²)`, the lower-order bound with
`ν = ε⁻¹ (2 γ⁻¹) + 1`, and the pointwise identity between the GT integrand and
the reduced-solution integrand. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace PaperFormalization.Internal

/-- Principal coefficients `(ε + ‖x‖²) δ_{ij}` of the reduced homogeneous operator. -/
@[expose] noncomputable def section5_a01_gt811_coeff {d : ℕ} (ε : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if i = j then ε + ‖x‖ ^ 2 else 0

/-- The principal coefficients are C^∞. -/
theorem section5_a01_gt811_coeff_contDiff {d : ℕ} (ε : ℝ) (i j : Fin d) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (section5_a01_gt811_coeff ε i j) := by
  by_cases h : i = j
  · have : section5_a01_gt811_coeff ε i j = fun x => ε + ‖x‖ ^ 2 := by
      funext x
      simp [section5_a01_gt811_coeff, h]
    rw [this]
    exact contDiff_const.add (contDiff_norm_sq ℝ)
  · have : section5_a01_gt811_coeff ε i j = fun _ => 0 := by
      funext x
      simp [section5_a01_gt811_coeff, h]
    rw [this]
    exact contDiff_const

/-- The quadratic form of the principal coefficients. -/
theorem section5_a01_gt811_coeff_quadratic {d : ℕ} (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, section5_a01_gt811_coeff ε i j x * ξ i * ξ j =
      (ε + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 := by
  have hn : ‖ξ‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [section5_a01_gt811_coeff, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- Ellipticity with `λ = ε`. -/
theorem section5_a01_gt811_coeff_elliptic {d : ℕ} (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ε * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, section5_a01_gt811_coeff ε i j x * ξ i * ξ j := by
  rw [section5_a01_gt811_coeff_quadratic]
  nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖ξ‖)]

/-- Frobenius bound `Λ = d (ε + R²)` on the ball. -/
theorem section5_a01_gt811_coeff_frobenius {d : ℕ} {ε R : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∑ i : Fin d, ∑ j : Fin d, |section5_a01_gt811_coeff ε i j x| ^ 2 ≤
      ((d : ℝ) * (ε + R ^ 2)) ^ 2 := by
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hb (i j : Fin d) : |section5_a01_gt811_coeff ε i j x| ^ 2 ≤ (ε + R ^ 2) ^ 2 := by
    unfold section5_a01_gt811_coeff
    split_ifs
    · rw [sq_abs]
      have h0 : 0 ≤ ε + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have h1 : ε + ‖x‖ ^ 2 ≤ ε + R ^ 2 := by nlinarith [norm_nonneg x]
      exact pow_le_pow_left₀ h0 h1 2
    · simp only [abs_zero]
      nlinarith [sq_nonneg (ε + R ^ 2)]
  calc ∑ i : Fin d, ∑ j : Fin d, |section5_a01_gt811_coeff ε i j x| ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, (ε + R ^ 2) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = ((d : ℝ) * (ε + R ^ 2)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Lower-order bound with `b = c = 0`, `z = -2/γ`, `λ = ε`, `ν = ε⁻¹ (2 γ⁻¹) + 1`. -/
theorem section5_a01_gt811_lower_order_bound (d : ℕ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ε ^ (-2 : ℤ) * ∑ _i : Fin d, (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2) +
      ε ^ (-1 : ℤ) * |-(2 * γ⁻¹)| ≤ (ε⁻¹ * (2 * γ⁻¹) + 1) ^ 2 := by
  have hX : 0 ≤ ε⁻¹ * (2 * γ⁻¹) := by positivity
  have h2 : |-(2 * γ⁻¹)| = 2 * γ⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [h2, zpow_neg_one]
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Finset.sum_const_zero, mul_zero, zero_add]
  nlinarith [hX]

/-- A ball is a proper subset in positive dimension. -/
theorem section5_a01_gt811_ball_ne_univ {d : ℕ} (hd : 1 ≤ d) (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ≠ Set.univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro h
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d)) (h ▸ Metric.isBounded_ball)

/-- Coordinate expansion of a linear functional on Euclidean space. -/
theorem section5_a01_gt811_fderiv_coord_expand {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L v = ∑ i, v i * L (PiLp.single 2 i (1 : ℝ)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    smul_eq_mul]

/-- The GT flux `Σ_j a^{ij} D_j u + b^i u` with these coefficients. -/
theorem section5_a01_gt811_flux_eq {d : ℕ} (ε : ℝ) (i : Fin d)
    (x g : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∑ j, section5_a01_gt811_coeff ε i j x * g j + 0 * r = (ε + ‖x‖ ^ 2) * g i := by
  simp only [section5_a01_gt811_coeff, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, add_zero]

/-- The GT 8.11 integrand equals the reduced-solution integrand pointwise. -/
theorem section5_a01_gt811_integrand_eq {d : ℕ} (ε γ : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) (r p : ℝ) :
    ∑ i, (∑ j, section5_a01_gt811_coeff ε i j x * g j + 0 * r) * L (PiLp.single 2 i (1 : ℝ)) -
      (∑ i, 0 * g i + -(2 * γ⁻¹) * r) * p =
    L ((ε + 1 * ‖x‖ ^ 2) • g) + 2 * γ⁻¹ * r * p := by
  rw [map_smul, smul_eq_mul, section5_a01_gt811_fderiv_coord_expand L g, Finset.mul_sum]
  simp only [section5_a01_gt811_flux_eq]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_assoc]
  ring

/-- L² functions on a ball are integrable there. -/
theorem section5_a01_gt811_integrable_of_memLp_ball {d : ℕ} {R : ℝ}
    {β : Type*} [NormedAddCommGroup β]
    {f : EuclideanSpace ℝ (Fin d) → β}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact hf.integrable one_le_two

/-- The weighted gradient component `(ε + ‖x‖²) (∇u)_i` is integrable on the ball. -/
theorem section5_a01_gt811_integrable_flux {d : ℕ} {R ε : ℝ} (hε : 0 < ε) (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : Integrable g (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable (fun x => (ε + ‖x‖ ^ 2) * g x i)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  refine (hg.norm.const_mul (ε + R ^ 2)).mono'
    ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) => v i).comp_aestronglyMeasurable
        hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hs : 0 < ε + ‖x‖ ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul (by nlinarith [norm_nonneg x]) (PiLp.norm_apply_le (g x) i) (norm_nonneg _)
    (by nlinarith [sq_nonneg R])

/-- The weighted gradient `(ε + ‖x‖²) ∇u` is integrable on the ball. -/
theorem section5_a01_gt811_integrable_weight_smul {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : Integrable g (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable (fun x => (ε + 1 * ‖x‖ ^ 2) • g x)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  refine (hg.norm.const_mul (ε + R ^ 2)).mono'
    ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hs : 0 < ε + 1 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (norm_nonneg _)

end PaperFormalization.Internal

end
