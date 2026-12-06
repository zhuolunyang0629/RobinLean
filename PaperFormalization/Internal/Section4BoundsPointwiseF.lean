module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import PaperFormalization.Internal.Section4BoundsGeometry

/-! The conditional pointwise estimate for the Section 4 vector error F. -/

set_option autoImplicit false

public section

open scoped ENNReal NNReal ContDiff
open MeasureTheory
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The frozen offset `e t` in Lemma 4.1. -/
noncomputable def section4BoundsOffset {d : ℕ} {R : ℝ} (μ : ℝ)
    (h : Fin 2 → section4C2Graph d R) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2

/-- Conditional pointwise F estimate, with the two fibre integrability facts explicit. -/
theorem section4_f_pointwise_bound_conditional
    {d : ℕ} {R : ℝ} (γ ε μ : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (σ : ℝ≥0) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    (dval : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Db F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hAbs : IntegrableOn (fun z => |dval t z|) (Set.Ioo (-ε) ε))
    (hVec : IntegrableOn (fun z => dval t z • section4BoundsCrossTerm ε h t z)
      (Set.Ioo (-ε) ε))
    (hF : F t = -((2 * ε)⁻¹ •
        (∫ z in Set.Ioo (-ε) ε, dval t z • section4BoundsCrossTerm ε h t z)) -
        section4BoundsOffset μ h t • Db t) :
    ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal (section4BoundsConstant γ M) *
      (ENNReal.ofReal (ε * ‖t‖) *
          ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dval t z|)) +
        ENNReal.ofReal |section4BoundsOffset μ h t| * ENNReal.ofReal ‖Db t‖) := by
  let I : Set ℝ := Set.Ioo (-ε) ε
  let J : ℝ := ∫ z in I, |dval t z|
  let K : ℝ := 2 * (M 0 + M 1) * ε * ‖t‖
  have hC := section4_bounds_constant_facts γ M hγ hM
  have hCpos : 0 < section4BoundsConstant γ M := hC.1
  have hCone : 1 ≤ section4BoundsConstant γ M := hC.2.1
  have hCcross : 2 * (M 0 + M 1) ≤ section4BoundsConstant γ M := hC.2.2.1
  have hc {z : ℝ} (hz : z ∈ Set.Icc (-ε) ε) :
      ‖section4BoundsCrossTerm ε h t z‖ ≤ 2 * (M 0 + M 1) * ε * ‖t‖ :=
    section4_bounds_cross_term_bound σ M hM h hNorm hjet ht
      (ε := ε) (z := z) hz
  have hAbsInt : Integrable (fun z => |dval t z|) (volume.restrict I) := by
    simpa [I] using hAbs.integrable
  have hVecInt : Integrable
      (fun z => dval t z • section4BoundsCrossTerm ε h t z) (volume.restrict I) := by
    simpa [I] using hVec.integrable
  have hnormInt : Integrable
      (fun z => ‖dval t z • section4BoundsCrossTerm ε h t z‖) (volume.restrict I) := hVecInt.norm
  have hmajorInt : Integrable (fun z => |dval t z| * K) (volume.restrict I) :=
    by simpa [mul_comm] using hAbsInt.const_mul K
  have hpoint : ∀ᵐ z ∂(volume.restrict I),
      ‖dval t z • section4BoundsCrossTerm ε h t z‖ ≤ |dval t z| * K := by
    filter_upwards [ae_restrict_mem (by simp [I] : MeasurableSet I)] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    have hz' : z ∈ Set.Icc (-ε) ε := ⟨hz.1.le, hz.2.le⟩
    exact mul_le_mul_of_nonneg_left (hc hz') (abs_nonneg _)
  have hmono := integral_mono_ae hnormInt hmajorInt hpoint
  have hmajorEq : (∫ z in I, |dval t z| * K) = K * J := by
    simp [J, integral_mul_const, mul_comm]
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall (fun z => abs_nonneg (dval t z))
  have hvector : ‖∫ z in I, dval t z • section4BoundsCrossTerm ε h t z‖ ≤ K * J := by
    calc
      _ ≤ ∫ z in I, ‖dval t z • section4BoundsCrossTerm ε h t z‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z in I, |dval t z| * K := hmono
      _ = K * J := hmajorEq
  have hInv : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hFreal : ‖F t‖ ≤ (M 0 + M 1) * ‖t‖ * J +
      |section4BoundsOffset μ h t| * ‖Db t‖ := by
    rw [hF]
    calc
      _ ≤ ‖-((2 * ε)⁻¹ •
          (∫ z in I, dval t z • section4BoundsCrossTerm ε h t z))‖ +
          ‖section4BoundsOffset μ h t • Db t‖ := by
        simpa [I] using norm_sub_le
          (-(2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε,
            dval t z • section4BoundsCrossTerm ε h t z))
          (section4BoundsOffset μ h t • Db t)
      _ = (2 * ε)⁻¹ *
          ‖∫ z in I, dval t z • section4BoundsCrossTerm ε h t z‖ +
          |section4BoundsOffset μ h t| * ‖Db t‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hInv,
          norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * ε)⁻¹ * (K * J) +
          |section4BoundsOffset μ h t| * ‖Db t‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hvector (le_of_lt hInv)) le_rfl
      _ = (M 0 + M 1) * ‖t‖ * J +
          |section4BoundsOffset μ h t| * ‖Db t‖ := by
        dsimp [K]
        field_simp [ne_of_gt hε]
  let a : ℝ := ε * ‖t‖
  let b : ℝ := (2 * ε)⁻¹ * J
  let q : ℝ := |section4BoundsOffset μ h t|
  let r : ℝ := ‖Db t‖
  have hMs : M 0 + M 1 ≤ section4BoundsConstant γ M / 2 := by linarith [hCcross]
  have hFirst : (M 0 + M 1) * ‖t‖ * J ≤
      section4BoundsConstant γ M * (a * b) := by
    calc
      _ = (M 0 + M 1) * (‖t‖ * J) := by ring
      _ ≤ (section4BoundsConstant γ M / 2) * (‖t‖ * J) :=
        mul_le_mul_of_nonneg_right hMs (mul_nonneg (norm_nonneg _) hJ)
      _ = section4BoundsConstant γ M * (a * b) := by
        dsimp [a, b]
        field_simp [ne_of_gt hε]
  have hSecond : q * r ≤ section4BoundsConstant γ M * (q * r) := by
    dsimp [q, r]
    calc
      _ = 1 * (|section4BoundsOffset μ h t| * ‖Db t‖) := by ring
      _ ≤ section4BoundsConstant γ M * (|section4BoundsOffset μ h t| * ‖Db t‖) :=
        mul_le_mul_of_nonneg_right hCone
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hFreal' : ‖F t‖ ≤ section4BoundsConstant γ M * (a * b + q * r) := by
    calc
      _ ≤ (M 0 + M 1) * ‖t‖ * J + q * r := by simpa [q, r] using hFreal
      _ ≤ section4BoundsConstant γ M * (a * b) +
          section4BoundsConstant γ M * (q * r) := add_le_add hFirst hSecond
      _ = section4BoundsConstant γ M * (a * b + q * r) := by ring
  have hLift : ENNReal.ofReal (section4BoundsConstant γ M * (a * b + q * r)) =
      ENNReal.ofReal (section4BoundsConstant γ M) *
        (ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal q * ENNReal.ofReal r) := by
    calc
      _ = ENNReal.ofReal (section4BoundsConstant γ M) * ENNReal.ofReal (a * b + q * r) :=
        ENNReal.ofReal_mul (le_of_lt hCpos)
      _ = ENNReal.ofReal (section4BoundsConstant γ M) *
          (ENNReal.ofReal (a * b) + ENNReal.ofReal (q * r)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (section4BoundsConstant γ M * (a * b + q * r)) :=
      ENNReal.ofReal_le_ofReal hFreal'
    _ = _ := by
      rw [hLift]


end PaperFormalization.Internal

end
