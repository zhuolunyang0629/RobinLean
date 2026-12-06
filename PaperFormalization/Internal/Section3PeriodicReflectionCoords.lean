module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Coordinates for the periodic reflection: the vertical unit vector `Q⁻¹(0,1)`, the vertical flip,
and the affine layer maps of the even `4r`-periodic fold. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Coordinates

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The unit vertical vector `Q⁻¹(0, 1)`. -/
@[expose] noncomputable def section3ReflUp
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ)) : EuclideanSpace ℝ (Fin n) :=
  Q.symm (WithLp.toLp 2 (0, 1))

variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

theorem section3_refl_Q_up : Q (section3ReflUp Q) = WithLp.toLp 2 (0, 1) :=
  Q.apply_symm_apply _

theorem section3_refl_fst_add (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (Q (z + t • section3ReflUp Q)).fst = (Q z).fst := by
  rw [map_add, map_smul, section3_refl_Q_up]
  simp

theorem section3_refl_snd_add (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (Q (z + t • section3ReflUp Q)).snd = (Q z).snd + t := by
  rw [map_add, map_smul, section3_refl_Q_up]
  simp

omit [InnerProductSpace ℝ F] in
theorem section3_refl_withLp_ext {x y : WithLp 2 (F × ℝ)} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h₁ h₂)

theorem section3_refl_symm_toLp (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Q.symm (WithLp.toLp 2 ((Q z).fst, t)) = z + (t - (Q z).snd) • section3ReflUp Q := by
  apply Q.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply section3_refl_withLp_ext
  · rw [section3_refl_fst_add, WithLp.toLp_fst]
  · rw [section3_refl_snd_add, WithLp.toLp_snd]
    ring

theorem section3_refl_up_snd : (Q (section3ReflUp Q)).snd = 1 := by
  rw [section3_refl_Q_up]
  rfl

theorem section3_refl_norm_up : ‖section3ReflUp Q‖ = 1 := by
  rw [section3ReflUp, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_one]
  norm_num

theorem section3_refl_inner_up (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (section3ReflUp Q) z = (Q z).snd := by
  rw [← Q.inner_map_map, section3_refl_Q_up, WithLp.prod_inner_apply]
  simp

/-- The vertical coordinate `(Q z).snd` as a continuous linear functional. -/
@[expose] noncomputable def section3ReflHeight : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ F ℝ).comp
    (Q.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (F × ℝ))

theorem section3_refl_height_apply (z : EuclideanSpace ℝ (Fin n)) :
    section3ReflHeight Q z = (Q z).snd := rfl

theorem section3_refl_continuous_fst :
    Continuous fun z : EuclideanSpace ℝ (Fin n) => ‖(Q z).fst‖ :=
  (Continuous.comp (WithLp.continuous_fst ..) Q.continuous).norm

theorem section3_refl_continuous_snd :
    Continuous fun z : EuclideanSpace ℝ (Fin n) => (Q z).snd :=
  (section3ReflHeight Q).continuous

/-- Negation of the vertical coordinate on the L² product. -/
@[expose] noncomputable def section3ReflNegSnd : WithLp 2 (F × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ) where
  toFun p := WithLp.toLp 2 (p.fst, -p.snd)
  invFun p := WithLp.toLp 2 (p.fst, -p.snd)
  map_add' x y := section3_refl_withLp_ext (by simp) (by simp [add_comm])
  map_smul' c x := section3_refl_withLp_ext (by simp) (by simp)
  left_inv p := section3_refl_withLp_ext (by simp) (by simp)
  right_inv p := section3_refl_withLp_ext (by simp) (by simp)
  norm_map' p := by
    change ‖WithLp.toLp 2 (p.fst, -p.snd)‖ = ‖p‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp

/-- Reflection across the plane `(Q z).snd = 0`. -/
@[expose] noncomputable def section3ReflFlip :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Q.trans section3ReflNegSnd).trans Q.symm

theorem section3_refl_flip_apply (y : EuclideanSpace ℝ (Fin n)) :
    section3ReflFlip Q y = y + (-2 * (Q y).snd) • section3ReflUp Q := by
  have h : section3ReflFlip Q y = Q.symm (WithLp.toLp 2 ((Q y).fst, -(Q y).snd)) := rfl
  rw [h, section3_refl_symm_toLp, show -(Q y).snd - (Q y).snd = -2 * (Q y).snd by ring]

/-- The linear part of the `k`-th layer map: identity for even `k`, flip for odd `k`. -/
@[expose] noncomputable def section3ReflIso (k : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if Even k then LinearIsometryEquiv.refl ℝ _ else section3ReflFlip Q

theorem section3_refl_iso_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    section3ReflIso Q k y =
      y + (((-1 : ℝ) ^ k - 1) * (Q y).snd) • section3ReflUp Q := by
  unfold section3ReflIso
  split_ifs with hk
  · simp [hk.neg_one_pow]
  · rw [section3_refl_flip_apply, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
    norm_num

/-- Centre `2r(k − 2M)` of the `k`-th layer. -/
@[expose] noncomputable def section3ReflShift (r : ℝ) (M k : ℕ) : ℝ := 2 * r * ((k : ℝ) - 2 * M)

/-- The `k`-th layer map, an affine isometry sending the slab onto the `k`-th layer. -/
@[expose] noncomputable def section3ReflLayerMap (r : ℝ) (M k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  section3ReflIso Q k y + section3ReflShift r M k • section3ReflUp Q

/-- The layer map as a homeomorphism. -/
@[expose] noncomputable def section3ReflLayerHomeo (r : ℝ) (M k : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (section3ReflIso Q k).toHomeomorph.trans
    (Homeomorph.addRight (section3ReflShift r M k • section3ReflUp Q))

theorem section3_refl_layerHomeo_coe (r : ℝ) (M k : ℕ) :
    ⇑(section3ReflLayerHomeo Q r M k) = section3ReflLayerMap Q r M k := rfl

theorem section3_refl_layerMap_eq (r : ℝ) (M k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    section3ReflLayerMap Q r M k y = y + (((-1 : ℝ) ^ k - 1) * (Q y).snd +
      section3ReflShift r M k) • section3ReflUp Q := by
  rw [section3ReflLayerMap, section3_refl_iso_apply, add_assoc, ← add_smul]

theorem section3_refl_layerMap_fst (r : ℝ) (M k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (Q (section3ReflLayerMap Q r M k y)).fst = (Q y).fst := by
  rw [section3_refl_layerMap_eq, section3_refl_fst_add]

theorem section3_refl_layerMap_snd (r : ℝ) (M k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (Q (section3ReflLayerMap Q r M k y)).snd =
      (-1 : ℝ) ^ k * (Q y).snd + section3ReflShift r M k := by
  rw [section3_refl_layerMap_eq, section3_refl_snd_add]
  ring

theorem section3_refl_layerMap_measurePreserving (r : ℝ) (M k : ℕ) :
    MeasurePreserving (section3ReflLayerMap Q r M k) :=
  (measurePreserving_add_right volume (section3ReflShift r M k • section3ReflUp Q)).comp
    (section3ReflIso Q k).measurePreserving

theorem section3_refl_layerMap_measurableEmbedding (r : ℝ) (M k : ℕ) :
    MeasurableEmbedding (section3ReflLayerMap Q r M k) :=
  (section3ReflLayerHomeo Q r M k).measurableEmbedding

theorem section3_refl_layerMap_contDiff (r : ℝ) (M k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (section3ReflLayerMap Q r M k) :=
  (section3ReflIso Q k).contDiff.add contDiff_const

/-- `D(layer map) = section3ReflIso`. -/
theorem section3_refl_layerMap_hasFDerivAt (r : ℝ) (M k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (section3ReflLayerMap Q r M k)
      ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y := by
  have h := ((section3ReflIso Q k).toContinuousLinearEquiv :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt (x := y)
  exact h.add_const (section3ReflShift r M k • section3ReflUp Q)

end Coordinates

end PaperFormalization.Internal
