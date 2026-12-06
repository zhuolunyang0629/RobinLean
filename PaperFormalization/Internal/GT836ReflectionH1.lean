module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionH1Half
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.NormNum

/-! # GT 8.36 flat-boundary reflection: H1 -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Convenience form of the half-ball integral split for an integrable function. -/
theorem gt836Reflection_integral_ball_of_integrable {n : ℕ} (j : Fin n) (r : ℝ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : IntegrableOn f (Metric.ball 0 r)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f x) =
      ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        f x + f (gt836ReflectionIsometry j x) := by
  have hR := gt836Reflection_measurePreserving_upper_to_lower j r
  exact gt836Reflection_integral_ball j r f (hf.mono_set (fun _ hx => hx.1))
    (hR.integrable_comp_emb (gt836ReflectionIsometry j).toHomeomorph.measurableEmbedding
      |>.mpr (hf.mono_set (fun _ hx => hx.1)))

/-- Even reflection of an H¹ pair across a flat portion has the signed weak
gradient on the whole ball, including tests crossing the plane. -/
theorem gt836Reflection_has_weak_gradient {n : ℕ} (j : Fin n) (r : ℝ)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Sobolev.has_weak_gradient_on W u D)
    (hu : MemLp u 2 (volume.restrict (W : Set _)))
    (hD : MemLp D 2 (volume.restrict (W : Set _))) :
    Sobolev.has_weak_gradient_on
      ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
      (fun x => u (gt836ReflectionFold j x)) (gt836ReflectionGradient j D) := by
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let R := gt836ReflectionIsometry j
  let ue := fun x => u (gt836ReflectionFold j x)
  let De := gt836ReflectionGradient j D
  have hue : MemLp ue 2 (volume.restrict (B : Set _)) :=
    gt836Reflection_memLp_fold j r (hW ▸ hu)
  have hDe : MemLp De 2 (volume.restrict (B : Set _)) :=
    gt836Reflection_memLp_gradient j r (hW ▸ hD)
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
      (hue.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDe.locallyIntegrable one_le_two), ?_⟩
  intro v φ
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  let Lf := fun x => φ x * inner ℝ v (De x)
  let Rf := fun x => fderiv ℝ φ x v * ue x
  have hlB : IntegrableOn Lf B := (hDe.integrable one_le_two).const_inner v |>.mul_of_top_right
    (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)
  have hrB : IntegrableOn Rf B := (hue.integrable one_le_two).mul_of_top_right
    (gt836Reflection_test_direction_memLp v hφ1 φ.hasCompactSupport _)
  have hinner (a b : EuclideanSpace ℝ (Fin n)) :
      inner ℝ a (R b) = inner ℝ (R a) b := by
    have hh := R.inner_map_map a (R b)
    rw [gt836ReflectionIsometry_involution] at hh
    exact hh.symm
  have hzero : (∫ x in B, Lf x + Rf x) = 0 := by
    change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, Lf x + Rf x) = 0
    rw [gt836Reflection_integral_ball_of_integrable j r
      (f := fun x => Lf x + Rf x) (hlB.add hrB)]
    have hh := gt836Reflection_halfball_test j r W hW hw hu hD v
      φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    rw [hW] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j)).measurableSet :
        MeasurableSet {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})]
      with x hx
    have hRx : R x j < 0 := by
      change gt836ReflectionIsometry j x j < 0
      simpa only [gt836ReflectionIsometry_apply, ite_true] using neg_lt_zero.mpr hx.2
    dsimp only [Lf, Rf, De, ue]
    rw [gt836ReflectionGradient_upper j D hx.2,
      gt836ReflectionGradient_lower j D hRx,
      gt836ReflectionFold_upper j hx.2, gt836ReflectionFold_lower j hRx,
      gt836ReflectionIsometry_involution, hinner]
    ring
  rw [integral_add hlB hrB] at hzero
  have hleft : (∫ x in B, Lf x) = ∫ x, Lf x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Lf, φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hDφ (x : EuclideanSpace ℝ (Fin n)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction B ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hright : (∫ x in B, Rf x) = ∫ x, Rf x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh := (TestFunction.lineDerivCLM ℝ v φ : TestFunction B ℝ ⊤).zero_on_compl hx
    simp only [hDφ] at hh
    simp only [Rf, hh, Pi.zero_apply, zero_mul]
  rw [hleft, hright] at hzero
  simpa only [Lf, Rf, hDφ] using eq_neg_of_add_eq_zero_left hzero

end PaperFormalization.Internal
