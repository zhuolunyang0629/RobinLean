module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionTransport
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
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.NormNum

/-! # GT 8.36 flat-boundary reflection: WeakForm -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- A compact C¹ test gives an integrable weak-form integrand on a half-ball. -/
theorem gt836Reflection_weak_integrable {n : ℕ} (j : Fin n) (r : ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (hg : MemLp g 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) :
    IntegrableOn (fun x => (∑ i, P i x *
      fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) + g x * ψ x)
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono (show {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} ⊆ Metric.ball 0 r from fun _ hx => hx.1)).trans_lt measure_ball_lt_top))
  apply Integrable.add
  · exact integrable_finsetSum _ (fun i _ =>
      ((hP i).mul (gt836Reflection_test_deriv_memLp i hψ hcψ μ)).integrable one_le_two)
  · exact (hg.mul (hψ.continuous.memLp_top_of_hasCompactSupport hcψ μ)).integrable
      one_le_two

/-- Exact transport of the scalar divergence weak form across the plane. -/
theorem gt836Reflection_integral_weak_form {n : ℕ} (j : Fin n) (r : ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (hg : MemLp g 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      (∑ i, gt836ReflectionSign j x i * P i (gt836ReflectionFold j x) *
        fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) +
        g (gt836ReflectionFold j x) * ψ x) =
    ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
      (∑ i, P i x * fderiv ℝ (fun y => ψ y + ψ (gt836ReflectionIsometry j y)) x
        (PiLp.single 2 i (1 : ℝ))) + g x * (ψ x + ψ (gt836ReflectionIsometry j x)) := by
  let ψR := fun x => ψ (gt836ReflectionIsometry j x)
  let H := fun x => (∑ i, gt836ReflectionSign j x i * P i (gt836ReflectionFold j x) *
      fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) +
      g (gt836ReflectionFold j x) * ψ x
  let Q := fun (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =>
    (∑ i, P i x * fderiv ℝ φ x (PiLp.single 2 i (1 : ℝ))) + g x * φ x
  have hψR : ContDiff ℝ 1 ψR := hψ.comp (gt836ReflectionIsometry j).contDiff
  have hcψR : HasCompactSupport ψR :=
    hcψ.comp_homeomorph (gt836ReflectionIsometry j).toHomeomorph
  have hupper (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < x j) : H x = Q ψ x := by
    dsimp only [H, Q]
    simp only [gt836ReflectionFold_upper j hx, gt836ReflectionSign_upper j _ hx,
      one_mul]
  have hlower (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < x j) :
      H (gt836ReflectionIsometry j x) = Q ψR x := by
    have hRx : gt836ReflectionIsometry j x j < 0 := by
      simpa only [gt836ReflectionIsometry_apply, ite_true] using neg_lt_zero.mpr hx
    dsimp only [H, Q, ψR]
    simp only [gt836ReflectionFold_lower j hRx, gt836ReflectionSign_lower j _ hRx,
      gt836ReflectionIsometry_involution, gt836Reflection_fderiv_comp j _ hψ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmem : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
      x ∈ {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} := ae_restrict_mem
    (Metric.isOpen_ball.measurableSet.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j)).measurableSet :
      MeasurableSet {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
  have hu := (gt836Reflection_weak_integrable j r P g hP hg hψ hcψ).congr
    (hmem.mono (fun x hx => (hupper x hx.2).symm))
  have hl := (gt836Reflection_weak_integrable j r P g hP hg hψR hcψR).congr
    (hmem.mono (fun x hx => (hlower x hx.2).symm))
  rw [gt836Reflection_integral_ball j r H hu hl]
  apply integral_congr_ae
  filter_upwards [hmem] with x hx
  rw [hupper x hx.2, hlower x hx.2]
  dsimp only [Q, ψR]
  simp only [gt836Reflection_fderiv_symm j _ hψ, gt836Reflection_fderiv_comp j _ hψ, mul_add, Finset.sum_add_distrib]
  ring
/-- The reflected coefficients and gradient contract to the reflected flux. -/
theorem gt836Reflection_coefficient_gradient {n : ℕ} (j : Fin n)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ k, (gt836ReflectionSign j x i * gt836ReflectionSign j x k *
      A i k (gt836ReflectionFold j x)) * gt836ReflectionGradient j D x k) =
    gt836ReflectionSign j x i *
      (∑ k, A i k (gt836ReflectionFold j x) * D (gt836ReflectionFold j x) k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [gt836ReflectionGradient, PiLp.toLp_apply]
  calc
    _ = gt836ReflectionSign j x i *
        (gt836ReflectionSign j x k * gt836ReflectionSign j x k) *
        (A i k (gt836ReflectionFold j x) * D (gt836ReflectionFold j x) k) := by ring
    _ = _ := by rw [gt836ReflectionSign_sq, mul_one]

/-- The weak conormal equation reflects across the flat interface. This
statement isolates the equation from the independent H¹ extension theorem. -/
theorem gt836Reflection_crossing_equation {n : ℕ} (j : Fin n) (r : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hD : MemLp D 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (hA : ∀ i k, MemLp (A i k) ∞ (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (hg : MemLp g 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
    (heq : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball 0 r →
      (∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        ∑ i, ∑ k, A i k x * D x k * fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) =
      ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        (∑ i, F i x * fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) - g x * ψ x) :
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball 0 r →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ∑ i, ∑ k, (gt836ReflectionSign j x i * gt836ReflectionSign j x k *
          A i k (gt836ReflectionFold j x)) * gt836ReflectionGradient j D x k *
          fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (∑ i, gt836ReflectionSign j x i * F i (gt836ReflectionFold j x) *
          fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ))) -
          g (gt836ReflectionFold j x) * ψ x := by
  intro ψ hψ hcψ hsψ
  let P := fun i x => ∑ k, A i k x * D x k
  have hP : ∀ i, MemLp (P i) 2 (volume.restrict
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}) := by
    intro i
    exact memLp_finsetSum _ (fun k _ =>
      (hA i k).mul (hD.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)))
  have hl := gt836Reflection_integral_weak_form j r P (fun _ => 0) hP MemLp.zero hψ hcψ
  have hr := gt836Reflection_integral_weak_form j r F (fun x => -g x) hF hg.neg hψ hcψ
  have hsymm := gt836Reflection_test_symm j r hψ hcψ hsψ
  have hsource := heq _ hsymm.1 hsymm.2.1 hsymm.2.2
  simp only [zero_mul, add_zero] at hl
  simp only [neg_mul, ← sub_eq_add_neg] at hr
  calc
    _ = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ∑ i, gt836ReflectionSign j x i * P i (gt836ReflectionFold j x) *
          fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ)) := by
      congr 1
      funext x
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, gt836Reflection_coefficient_gradient]
    _ = ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        ∑ i, P i x * fderiv ℝ (fun y => ψ y + ψ (gt836ReflectionIsometry j y)) x
          (PiLp.single 2 i (1 : ℝ)) := hl
    _ = _ := by
      rw [hr]
      simpa only [P, Finset.sum_mul] using hsource

end PaperFormalization.Internal
