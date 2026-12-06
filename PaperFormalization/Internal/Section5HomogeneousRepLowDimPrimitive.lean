module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral primitives in the measure-preserving one-dimensional Euclidean chart. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_primitive_ibp_interval {g φ : ℝ → ℝ}
    (hg : Integrable g) (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ x in a..b, φ x * g x) =
      -(∫ x in a..b, deriv φ x * (∫ t in (0 : ℝ)..x, g t)) := by
  have hab : a ≤ b := ha.trans hb
  have hP := (hg.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simpa only [uIcc_of_le hab, mem_Icc] using And.intro ha hb)
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have heq := hφac.integral_mul_deriv_eq_deriv_mul hP
  have hderiv := _root_.LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable
  have hi : (∫ x in a..b, φ x * deriv (fun y => ∫ t in (0 : ℝ)..y, g t) x) =
      ∫ x in a..b, φ x * g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with x hx _
    rw [(hx 0).deriv]
  rw [hi, hφa, hφb] at heq
  simpa only [zero_mul, sub_self, zero_sub] using heq

theorem section5_a01_primitive_ibp {g φ : ℝ → ℝ}
    (hg : Integrable g) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    (∫ x, φ x * g x) =
      -(∫ x, deriv φ x * (∫ t in (0 : ℝ)..x, g t)) := by
  obtain ⟨r, hr⟩ := hcφ.isBounded.subset_ball (0 : ℝ)
  let A := max r 0 + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_right r 0]
  have hs : tsupport φ ⊆ Ioo (-A) A := by
    intro x hx
    have hx' := hr hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx'
    dsimp [A]
    constructor <;> linarith [le_max_left r 0]
  have hva : φ (-A) = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl (-A)) (hs hx).1)
  have hvb : φ A = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl A) (hs hx).2)
  have hleft : Function.support (fun x => φ x * g x) ⊆ Ioc (-A) A := by
    intro x hx
    exact Ioo_subset_Ioc_self (hs (subset_tsupport _ (Function.support_mul_subset_left _ _ hx)))
  have hright : Function.support (fun x => deriv φ x * (∫ t in (0 : ℝ)..x, g t)) ⊆
      Ioc (-A) A := by
    intro x hx
    exact Ioo_subset_Ioc_self (hs (support_deriv_subset
      (Function.support_mul_subset_left _ _ hx)))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hleft,
    ← intervalIntegral.integral_eq_integral_of_support_subset hright]
  exact section5_a01_primitive_ibp_interval hg hφ (neg_nonpos.mpr hA.le) hA.le hva hvb


@[expose] noncomputable def section5_a01_line :
    ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

theorem section5_a01_integrable_coordinate
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : Integrable g) :
    Integrable (fun t => section5_a01_line.symm (g (section5_a01_line t))) := by
  exact section5_a01_line.measurePreserving.integrable_comp_of_integrable
    (section5_a01_line.symm.toLinearIsometry.toContinuousLinearMap.integrable_comp hg)

theorem section5_a01_continuous_primitive
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : Integrable g) :
    Continuous (fun x => ∫ t in (0 : ℝ)..section5_a01_line.symm x,
      section5_a01_line.symm (g (section5_a01_line t))) := by
  exact (intervalIntegral.continuous_primitive
    (fun a b => (section5_a01_integrable_coordinate hg).intervalIntegrable) 0).comp
      section5_a01_line.symm.continuous

theorem section5_a01_weak_gradient_primitive
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : Integrable g) :
    Sobolev.has_weak_gradient_on Ω
      (fun x => ∫ t in (0 : ℝ)..section5_a01_line.symm x,
        section5_a01_line.symm (g (section5_a01_line t))) g := by
  let j := section5_a01_line
  let q : ℝ → ℝ := fun t => j.symm (g (j t))
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, q t
  refine ⟨(section5_a01_continuous_primitive hg).locallyIntegrable.locallyIntegrableOn _,
    hg.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro v φ
  let ψ : ℝ → ℝ := fun t => φ (j t)
  have hψ : ContDiff ℝ 1 ψ :=
    (φ.contDiff.of_le (by simp)).comp j.toLinearIsometry.toContinuousLinearMap.contDiff
  have hcψ : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph j.toHomeomorph
  have hq : Integrable q := section5_a01_integrable_coordinate hg
  have hv : v = (j.symm v) • j 1 := by
    rw [← map_smul j, smul_eq_mul, mul_one, j.apply_symm_apply]
  have hd (t : ℝ) : deriv ψ t = (fderiv ℝ φ (j t)) (j 1) := by
    exact ((φ.contDiff.differentiable (by simp) (j t)).hasFDerivAt.comp_hasDerivAt t
      j.toLinearIsometry.toContinuousLinearMap.hasDerivAt).deriv
  have htest (t : ℝ) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) (j t) =
        j.symm v * deriv ψ t := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top, hd, hv]
    simp only [map_smul, smul_eq_mul, j.symm_apply_apply, mul_one]
  have hinner (t : ℝ) : inner ℝ v (g (j t)) = j.symm v * q t := by
    simpa only [Real.inner_apply] using (j.symm.inner_map_map v (g (j t))).symm
  have hleft : (∫ x, φ x * inner ℝ v (g x)) =
      j.symm v * ∫ t, ψ t * q t := by
    rw [← j.measurePreserving.integral_comp j.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ t, j.symm v * (ψ t * q t) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hinner]
        change φ (j t) * (j.symm v * q t) = j.symm v * (φ (j t) * q t)
        ring
      _ = _ := integral_const_mul _ _
  have hright : (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x *
      (∫ t in (0 : ℝ)..j.symm x, q t)) =
        j.symm v * ∫ t, deriv ψ t * P t := by
    rw [← j.measurePreserving.integral_comp j.toHomeomorph.measurableEmbedding]
    simp only [htest, j.symm_apply_apply, mul_assoc]
    exact integral_const_mul _ _
  change (∫ x, φ x * inner ℝ v (g x)) =
    -(∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x *
      (∫ t in (0 : ℝ)..j.symm x, q t))
  rw [hleft, hright, section5_a01_primitive_ibp hq hψ hcψ, mul_neg]




end PaperFormalization.Internal
