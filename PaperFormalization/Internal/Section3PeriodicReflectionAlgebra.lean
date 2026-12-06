module

public import PaperFormalization.Internal.Section3PeriodicReflectionFold
public import PaperFormalization.Internal.GT836ReflectionTests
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

/-! # The statement's fold and flip on the layers, the layer isometries, and pointwise splitting. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Assembly

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- The statement's fold. -/
@[expose] noncomputable def section3ReflFold (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Q.symm (WithLp.toLp 2 ((Q z).fst, section3ReflTau r (Q z).snd))

/-- The statement's vertical flip by a factor `s`. -/
@[expose] noncomputable def section3ReflFlipBy (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Q.symm (WithLp.toLp 2 ((Q v).fst, s * (Q v).snd))

theorem section3_refl_fold_layer {r : ℝ} (hr : 0 < r) (M k : ℕ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : |(Q y).snd| < r) :
    section3ReflFold Q r (section3ReflLayerMap Q r M k y) = y ∧
      section3ReflSigma r (Q (section3ReflLayerMap Q r M k y)).snd = (-1 : ℝ) ^ k := by
  obtain ⟨h1, h2⟩ := section3_refl_tau_layer hr hy M k
  rw [section3_refl_layerMap_snd]
  refine ⟨?_, h2⟩
  rw [section3ReflFold, section3_refl_layerMap_fst, section3_refl_layerMap_snd, h1,
    section3_refl_symm_toLp, sub_self, zero_smul, add_zero]

theorem section3_refl_flipBy_layer (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    section3ReflFlipBy Q ((-1 : ℝ) ^ k) v = section3ReflIso Q k v := by
  rw [section3ReflFlipBy, section3_refl_symm_toLp, section3_refl_iso_apply,
    show (-1 : ℝ) ^ k * (Q v).snd - (Q v).snd = ((-1 : ℝ) ^ k - 1) * (Q v).snd by ring]

theorem section3_refl_iso_inner (k : ℕ) (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (section3ReflIso Q k w) = inner ℝ (section3ReflIso Q k v) w := by
  simp only [section3_refl_iso_apply, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]
  rw [real_inner_comm (section3ReflUp Q) v, section3_refl_inner_up, section3_refl_inner_up]
  ring

theorem section3_refl_neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem section3_refl_iso_horizontal (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    section3ReflIso Q k (v - (Q v).snd • section3ReflUp Q) =
      v - (Q v).snd • section3ReflUp Q := by
  have h : (Q (v - (Q v).snd • section3ReflUp Q)).snd = 0 := by
    rw [sub_eq_add_neg, ← neg_smul, section3_refl_snd_add]
    ring
  rw [section3_refl_iso_apply, h, mul_zero, zero_smul, add_zero]

theorem section3_refl_iso_up (k : ℕ) :
    section3ReflIso Q k (section3ReflUp Q) = (-1 : ℝ) ^ k • section3ReflUp Q := by
  rw [section3_refl_iso_apply, section3_refl_up_snd, mul_one,
    show section3ReflUp Q + ((-1 : ℝ) ^ k - 1) • section3ReflUp Q =
      (1 + ((-1 : ℝ) ^ k - 1)) • section3ReflUp Q by rw [add_smul, one_smul],
    show (1 : ℝ) + ((-1 : ℝ) ^ k - 1) = (-1 : ℝ) ^ k by ring]

/-- Pointwise splitting of one layer term into its horizontal and vertical parts. -/
theorem section3_refl_term_split (k : ℕ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c t : ℝ) (v D : EuclideanSpace ℝ (Fin n)) :
    c * inner ℝ v (section3ReflIso Q k D) + L v * t =
      ((1 * c) * inner ℝ (v - (Q v).snd • section3ReflUp Q) D +
        (1 * L (section3ReflIso Q k (v - (Q v).snd • section3ReflUp Q))) * t) +
      (Q v).snd * (((-1 : ℝ) ^ k * c) * inner ℝ (section3ReflUp Q) D +
        ((-1 : ℝ) ^ k * L (section3ReflIso Q k (section3ReflUp Q))) * t) := by
  have hinner : inner ℝ v (section3ReflIso Q k D) =
      inner ℝ (v - (Q v).snd • section3ReflUp Q) D +
        (-1 : ℝ) ^ k * (Q v).snd * inner ℝ (section3ReflUp Q) D := by
    rw [section3_refl_iso_inner, section3_refl_iso_apply]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  rw [hinner, section3_refl_iso_horizontal, section3_refl_iso_up]
  simp only [map_sub, map_smul, smul_eq_mul]
  linear_combination (-(Q v).snd * L (section3ReflUp Q) * t) * section3_refl_neg_one_pow_sq k

/-- A continuous bounded operator field applied to an integrable vector field is integrable. -/
theorem section3_refl_apply_integrable {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)} (hA : Continuous A)
    {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B) {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : Integrable V μ) : Integrable (fun y => A y (V y)) μ :=
  (hV.norm.const_mul B).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hV.aestronglyMeasurable))
    (Eventually.of_forall (fun y => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))))

/-- Bounded continuous compactly supported functions pulled back by a layer map. -/
theorem section3_refl_layer_memLp_top (r : ℝ) (M k : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun y => c (section3ReflLayerMap Q r M k y)) ∞ μ :=
  (hc.comp (section3ReflLayerHomeo Q r M k).continuous).memLp_top_of_hasCompactSupport
    (hcs.comp_homeomorph (section3ReflLayerHomeo Q r M k)) μ

end Assembly

end PaperFormalization.Internal
