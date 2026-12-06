module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Ring

/-! # GT 8.36 flat-boundary reflection: Geometry -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Reflection in the coordinate hyperplane, as a linear isometry. -/
@[expose] noncomputable def gt836ReflectionIsometry {n : ℕ} (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

@[simp] theorem gt836ReflectionIsometry_apply {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gt836ReflectionIsometry j x i = if i = j then -x i else x i := by
  simp only [gt836ReflectionIsometry, LinearIsometryEquiv.piLpCongrRight_apply,
    PiLp.toLp_apply]
  split_ifs <;> rfl

@[simp] theorem gt836ReflectionIsometry_involution {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionIsometry j (gt836ReflectionIsometry j x) = x := by
  ext i
  simp only [gt836ReflectionIsometry_apply]
  split_ifs <;> simp only [neg_neg]

theorem gt836ReflectionIsometry_measurePreserving {n : ℕ} (j : Fin n) :
    MeasurePreserving (gt836ReflectionIsometry j) volume volume :=
  (gt836ReflectionIsometry j).measurePreserving

theorem gt836Reflection_plane_null {n : ℕ} (j : Fin n) :
    volume {x : EuclideanSpace ℝ (Fin n) | x j = 0} = 0 := by
  have hs : MeasurableSet {x : Fin n → ℝ | x j = 0} :=
    (isClosed_eq (continuous_apply j) continuous_const).measurableSet
  have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hs.nullMeasurableSet
  exact h.trans (Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) j 0)

theorem gt836Reflection_ball_split {n : ℕ} (j : Fin n) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball 0 r) =
      volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} +
      volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0} := by
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x j ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not] using gt836Reflection_plane_null j)
  have heq : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =ᵐ[volume]
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} ∪
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0} := by
    filter_upwards [hne] with x hx
    simp only [mem_union, mem_ofPred_eq]
    apply propext
    constructor
    · intro hb
      rcases lt_or_gt_of_ne hx with ht | ht
      · exact Or.inr ⟨hb, ht⟩
      · exact Or.inl ⟨hb, ht⟩
    · rintro (h | h) <;> exact h.1
  rw [Measure.restrict_congr_set heq]
  apply Measure.restrict_union
  · exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2.le) hy.2)
  · exact Metric.isOpen_ball.measurableSet.inter
      (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j) continuous_const).measurableSet

@[simp] theorem gt836ReflectionIsometry_symm {n : ℕ} (j : Fin n) :
    (gt836ReflectionIsometry j).symm = gt836ReflectionIsometry j := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (gt836ReflectionIsometry j).injective
  rw [LinearIsometryEquiv.apply_symm_apply, gt836ReflectionIsometry_involution]

/-- Fold the lower half-space onto the upper half-space. -/
@[expose] noncomputable def gt836ReflectionFold {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if 0 ≤ x j then x else gt836ReflectionIsometry j x

/-- The coordinate signs of the reflected gradient and flux. -/
@[expose] noncomputable def gt836ReflectionSign {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if x j < 0 ∧ i = j then -1 else 1

@[simp] theorem gt836ReflectionSign_sq {n : ℕ} (j i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionSign j x i * gt836ReflectionSign j x i = 1 := by
  unfold gt836ReflectionSign
  split_ifs <;> norm_num

@[simp] theorem gt836ReflectionFold_upper {n : ℕ} (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < x j) : gt836ReflectionFold j x = x :=
  ite_eq_left hx.le

@[simp] theorem gt836ReflectionFold_lower {n : ℕ} (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j < 0) :
    gt836ReflectionFold j x = gt836ReflectionIsometry j x := ite_eq_right (not_le.mpr hx)

@[simp] theorem gt836ReflectionSign_upper {n : ℕ} (j i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < x j) :
    gt836ReflectionSign j x i = 1 := by
  simp only [gt836ReflectionSign, not_lt_of_ge hx.le, false_and, ite_false]

@[simp] theorem gt836ReflectionSign_lower {n : ℕ} (j i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j < 0) :
    gt836ReflectionSign j x i = if i = j then -1 else 1 := by
  simp only [gt836ReflectionSign, hx, true_and]

@[simp] theorem gt836ReflectionIsometry_mem_ball {n : ℕ} (j : Fin n)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionIsometry j x ∈ Metric.ball 0 r ↔ x ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

/-- The upper half-ball is the reflection preimage of the lower half-ball. -/
theorem gt836Reflection_upper_preimage {n : ℕ} (j : Fin n) (r : ℝ) :
    (gt836ReflectionIsometry j) ⁻¹'
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, gt836ReflectionIsometry_mem_ball,
    gt836ReflectionIsometry_apply, ite_true, neg_pos]

theorem gt836Reflection_lower_preimage {n : ℕ} (j : Fin n) (r : ℝ) :
    (gt836ReflectionIsometry j) ⁻¹'
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0} =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, gt836ReflectionIsometry_mem_ball,
    gt836ReflectionIsometry_apply, ite_true, neg_lt_zero]

theorem gt836Reflection_measurePreserving_lower_to_upper {n : ℕ} (j : Fin n) (r : ℝ) :
    MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0})
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}) := by
  have hR : MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict ((gt836ReflectionIsometry j) ⁻¹' {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}))
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}) :=
    (gt836ReflectionIsometry j).measurePreserving.restrict_preimage
      (Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j)).measurableSet)
  rw [gt836Reflection_upper_preimage] at hR
  exact hR

theorem gt836Reflection_measurePreserving_upper_to_lower {n : ℕ} (j : Fin n) (r : ℝ) :
    MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0}) := by
  have hR : MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict ((gt836ReflectionIsometry j) ⁻¹' {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0}))
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j < 0}) :=
    (gt836ReflectionIsometry j).measurePreserving.restrict_preimage
      (Metric.isOpen_ball.measurableSet.inter (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j) continuous_const).measurableSet)
  rw [gt836Reflection_lower_preimage] at hR
  exact hR

end PaperFormalization.Internal
