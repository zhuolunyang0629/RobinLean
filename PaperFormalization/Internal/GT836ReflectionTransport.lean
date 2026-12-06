module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum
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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # GT 8.36 flat-boundary reflection: Transport -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Integrate over the ball by reflecting its lower half onto its upper half. -/
theorem gt836Reflection_integral_ball {n : ℕ} (j : Fin n) (r : ℝ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : EuclideanSpace ℝ (Fin n) → V)
    (hu : IntegrableOn f {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
    (hl : IntegrableOn (fun x => f (gt836ReflectionIsometry j x))
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f x) =
      ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        f x + f (gt836ReflectionIsometry j x) := by
  have hR := gt836Reflection_measurePreserving_upper_to_lower j r
  have hemb := (gt836ReflectionIsometry j).toHomeomorph.measurableEmbedding
  have hfl := (hR.integrable_comp_emb hemb).mp hl
  rw [gt836Reflection_ball_split j r, integral_add_measure hu hfl,
    ← hR.integral_comp hemb f, ← integral_add hu hl]

/-- Folding transports every Lp class on the upper half-ball to the full ball. -/
theorem gt836Reflection_memLp_fold {n : ℕ} (j : Fin n) (r : ℝ)
    {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : MemLp f p (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})) :
    MemLp (fun x => f (gt836ReflectionFold j x)) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
  rw [gt836Reflection_ball_split j r, memLp_add_measure]
  constructor
  · apply MemLp.ae_eq (hf_Lp := hf)
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j)).measurableSet)] with x hx
    rw [gt836ReflectionFold_upper j hx.2]
  · have hR := gt836Reflection_measurePreserving_lower_to_upper j r
    apply MemLp.ae_eq (hf_Lp := hf.comp_measurePreserving hR)
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j) continuous_const).measurableSet)] with x hx
    rw [gt836ReflectionFold_lower j hx.2]
    rfl

/-- The signed even extension of a vector field. -/
@[expose] noncomputable def gt836ReflectionGradient {n : ℕ} (j : Fin n)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => gt836ReflectionSign j x i * D (gt836ReflectionFold j x) i)

@[simp] theorem gt836ReflectionGradient_upper {n : ℕ} (j : Fin n)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < x j) :
    gt836ReflectionGradient j D x = D x := by
  ext i
  simp only [gt836ReflectionGradient, PiLp.toLp_apply,
    gt836ReflectionSign_upper j i hx, gt836ReflectionFold_upper j hx, one_mul]

@[simp] theorem gt836ReflectionGradient_lower {n : ℕ} (j : Fin n)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j < 0) :
    gt836ReflectionGradient j D x =
      gt836ReflectionIsometry j (D (gt836ReflectionIsometry j x)) := by
  ext i
  simp only [gt836ReflectionGradient, PiLp.toLp_apply,
    gt836ReflectionSign_lower j i hx, gt836ReflectionFold_lower j hx,
    gt836ReflectionIsometry_apply]
  split_ifs <;> simp only [neg_one_mul, one_mul]

/-- The signed gradient reflection preserves Lp membership. -/
theorem gt836Reflection_memLp_gradient {n : ℕ} (j : Fin n) (r : ℝ)
    {p : ℝ≥0∞} {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : MemLp D p (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})) :
    MemLp (gt836ReflectionGradient j D) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
  rw [gt836Reflection_ball_split j r, memLp_add_measure]
  constructor
  · apply MemLp.ae_eq (hf_Lp := hD)
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j)).measurableSet)] with x hx
    exact (gt836ReflectionGradient_upper j D hx.2).symm
  · have hR := gt836Reflection_measurePreserving_lower_to_upper j r
    apply MemLp.ae_eq (hf_Lp := (hD.comp_measurePreserving hR).continuousLinearMap_comp
      (gt836ReflectionIsometry j).toContinuousLinearEquiv.toContinuousLinearMap)
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j) continuous_const).measurableSet)] with x hx
    exact (gt836ReflectionGradient_lower j D hx.2).symm

/-- Coordinate vectors transform by the same sign as the reflected gradient. -/
theorem gt836ReflectionIsometry_single {n : ℕ} (j i : Fin n) :
    gt836ReflectionIsometry j (PiLp.single 2 i (1 : ℝ)) =
      (if i = j then (-1 : ℝ) else 1) • PiLp.single 2 i (1 : ℝ) := by
  ext k
  simp only [gt836ReflectionIsometry_apply, PiLp.single_apply, PiLp.smul_apply,
    smul_eq_mul]
  by_cases hki : k = i
  · subst k
    simp only [ite_true]
    split_ifs <;> norm_num
  · simp only [hki, ite_false, neg_zero, mul_zero]
    split_ifs <;> rfl

/-- Chain rule for a test function composed with the reflection. -/
theorem gt836Reflection_fderiv_comp {n : ℕ} (j i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ψ (gt836ReflectionIsometry j y)) x
        (PiLp.single 2 i (1 : ℝ)) =
      (if i = j then (-1 : ℝ) else 1) *
        fderiv ℝ ψ (gt836ReflectionIsometry j x) (PiLp.single 2 i (1 : ℝ)) := by
  let hR := (gt836ReflectionIsometry j).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hψ.differentiable one_ne_zero (gt836ReflectionIsometry j x)).hasFDerivAt.comp x
    (hR.hasFDerivAt (x := x))
  change fderiv ℝ (ψ ∘ gt836ReflectionIsometry j) x (PiLp.single 2 i (1 : ℝ)) = _
  rw [hd.fderiv]
  change fderiv ℝ ψ (gt836ReflectionIsometry j x)
    (gt836ReflectionIsometry j (PiLp.single 2 i (1 : ℝ))) = _
  rw [gt836ReflectionIsometry_single, map_smul, smul_eq_mul]

/-- Symmetrization keeps an ambient compact test inside the same centered ball. -/
theorem gt836Reflection_test_symm {n : ℕ} (j : Fin n) (r : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Metric.ball 0 r) :
    ContDiff ℝ 1 (fun x => ψ x + ψ (gt836ReflectionIsometry j x)) ∧
    HasCompactSupport (fun x => ψ x + ψ (gt836ReflectionIsometry j x)) ∧
    tsupport (fun x => ψ x + ψ (gt836ReflectionIsometry j x)) ⊆ Metric.ball 0 r := by
  refine ⟨hψ.add (hψ.comp (gt836ReflectionIsometry j).contDiff),
    hcψ.add (hcψ.comp_homeomorph (gt836ReflectionIsometry j).toHomeomorph), ?_⟩
  apply (tsupport_add ψ (fun x => ψ (gt836ReflectionIsometry j x))).trans
  apply union_subset hsψ
  intro x hx
  have hRx := (tsupport_comp_subset_preimage ψ
    (gt836ReflectionIsometry j).continuous) hx
  exact (gt836ReflectionIsometry_mem_ball j r x).mp (hsψ hRx)

/-- Coordinate derivatives of a compact C¹ test are bounded in every measure. -/
theorem gt836Reflection_test_deriv_memLp {n : ℕ} (i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x => fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) ∞ μ := by
  have hc : Continuous (fun x => fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) :=
    (hcψ.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (PiLp.single 2 i (1 : ℝ))) (by simp) 
  exact hc.memLp_top_of_hasCompactSupport hs μ

/-- Coordinate chain rule for the symmetrized test. -/
theorem gt836Reflection_fderiv_symm {n : ℕ} (j i : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ψ y + ψ (gt836ReflectionIsometry j y)) x
      (PiLp.single 2 i (1 : ℝ)) =
    fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ)) +
      (if i = j then (-1 : ℝ) else 1) *
        fderiv ℝ ψ (gt836ReflectionIsometry j x) (PiLp.single 2 i (1 : ℝ)) := by
  rw [fderiv_fun_add (f := ψ) (g := fun y => ψ (gt836ReflectionIsometry j y)) (hψ.differentiable one_ne_zero x)
    ((hψ.comp (gt836ReflectionIsometry j).contDiff).differentiable one_ne_zero x),
    add_apply, gt836Reflection_fderiv_comp j i hψ]

end PaperFormalization.Internal
