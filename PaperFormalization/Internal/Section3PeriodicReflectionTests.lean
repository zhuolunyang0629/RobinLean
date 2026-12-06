module

public import PaperFormalization.Internal.Section3PeriodicReflectionCoords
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

/-! # Folded test functions `Σ_k a_k φ ∘ g_k`: smoothness, support, derivative, and vanishing of the
alternating sum on the faces. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Tests

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- The folded test `y ↦ Σ_{k < 4M} a_k φ(g_k y)`. -/
@[expose] noncomputable def section3ReflSum (r : ℝ) (M : ℕ) (a : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (4 * M), a k * φ (section3ReflLayerMap Q r M k y)

theorem section3_refl_sum_contDiff (r : ℝ) (M : ℕ) (a : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (section3ReflSum Q r M a φ) := by
  show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∑ k ∈ Finset.range (4 * M),
    a k * φ (section3ReflLayerMap Q r M k y))
  exact ContDiff.sum (fun k _ => contDiff_const.mul
    (hφ.comp (section3_refl_layerMap_contDiff Q r M k)))

theorem section3_refl_sum_hasCompactSupport (r : ℝ) (M : ℕ) (a : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hcφ : HasCompactSupport φ) :
    HasCompactSupport (section3ReflSum Q r M a φ) := by
  have h : section3ReflSum Q r M a φ = ∑ k ∈ Finset.range (4 * M),
      (fun y => a k * φ (section3ReflLayerMap Q r M k y)) := by
    funext y
    simp only [section3ReflSum, Finset.sum_apply]
  rw [h]
  exact HasCompactSupport.finset_sum (fun k _ =>
    HasCompactSupport.mul_left (f := fun _ => a k)
      (hcφ.comp_homeomorph (section3ReflLayerHomeo Q r M k)))

theorem section3_refl_sum_tsupport {ρ r : ℝ} (M : ℕ) (a : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hsφ : tsupport φ ⊆ {z | ‖(Q z).fst‖ < ρ}) :
    tsupport (section3ReflSum Q r M a φ) ⊆ {z | ‖(Q z).fst‖ < ρ} := by
  have hcl : tsupport (section3ReflSum Q r M a φ) ⊆
      ⋃ k ∈ Finset.range (4 * M), section3ReflLayerMap Q r M k ⁻¹' tsupport φ := by
    apply closure_minimal
    · intro y hy
      have hy' : ∑ k ∈ Finset.range (4 * M), a k * φ (section3ReflLayerMap Q r M k y) ≠ 0 := hy
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
      exact mem_iUnion₂.2 ⟨k, hk, subset_tsupport _ (right_ne_zero_of_mul hk')⟩
    · exact isClosed_biUnion_finset (fun k _ =>
        (isClosed_tsupport φ).preimage (section3ReflLayerHomeo Q r M k).continuous)
  intro y hy
  obtain ⟨k, _, hk⟩ := mem_iUnion₂.1 (hcl hy)
  have h := hsφ hk
  simpa only [mem_setOf_eq, section3_refl_layerMap_fst] using h

theorem section3_refl_sum_fderiv (r : ℝ) (M : ℕ) (a : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (y u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (section3ReflSum Q r M a φ) y u = ∑ k ∈ Finset.range (4 * M),
      a k * fderiv ℝ φ (section3ReflLayerMap Q r M k y) (section3ReflIso Q k u) := by
  have hd : ∀ k ∈ Finset.range (4 * M),
      HasFDerivAt (fun y => a k * φ (section3ReflLayerMap Q r M k y))
        (a k • ((fderiv ℝ φ (section3ReflLayerMap Q r M k y)).comp
          ((section3ReflIso Q k).toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) y := by
    intro k _
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp y
      (section3_refl_layerMap_hasFDerivAt Q r M k y)).const_mul (a k)
  have hs : fderiv ℝ (section3ReflSum Q r M a φ) y = ∑ k ∈ Finset.range (4 * M),
      a k • ((fderiv ℝ φ (section3ReflLayerMap Q r M k y)).comp
          ((section3ReflIso Q k).toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
    (HasFDerivAt.fun_sum hd).fderiv
  rw [hs, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => rfl)

theorem section3_refl_alt_sum_top (f : ℕ → ℝ) (hf : ∀ j, f (2 * j) = f (2 * j + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * f k = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hf N, (even_two_mul N).neg_one_pow, (odd_two_mul_add_one N).neg_one_pow]
    ring

theorem section3_refl_alt_sum_bot (f : ℕ → ℝ) (hf : ∀ j, f (2 * j + 1) = f (2 * j + 1 + 1))
    (N : ℕ) : ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * f k = f 0 - f (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, (even_two_mul N).neg_one_pow, (odd_two_mul_add_one N).neg_one_pow, hf N]
    ring

/-- The alternating folded test vanishes on both faces of the slab. -/
theorem section3_refl_sum_face {r H : ℝ} {M : ℕ} (hr : 0 < r) (hH : 0 < H)
    (hM : H + r ≤ 4 * r * M)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ0 : ∀ z, H ≤ |(Q z).snd| → φ z = 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : |(Q y).snd| = r) :
    section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ y = 0 := by
  have h4 : 4 * M = 2 * (2 * M) := by ring
  rcases (abs_eq hr.le).1 hy with hs | hs
  · have hf : ∀ j, φ (section3ReflLayerMap Q r M (2 * j) y) =
        φ (section3ReflLayerMap Q r M (2 * j + 1) y) := by
      intro j
      congr 1
      rw [section3_refl_layerMap_eq, section3_refl_layerMap_eq,
        (even_two_mul j).neg_one_pow, (odd_two_mul_add_one j).neg_one_pow, hs,
        section3ReflShift, section3ReflShift]
      congr 2
      push_cast
      ring
    rw [section3ReflSum, h4]
    exact section3_refl_alt_sum_top (fun k => φ (section3ReflLayerMap Q r M k y)) hf (2 * M)
  · have hf : ∀ j, φ (section3ReflLayerMap Q r M (2 * j + 1) y) =
        φ (section3ReflLayerMap Q r M (2 * j + 1 + 1) y) := by
      intro j
      have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      congr 1
      rw [section3_refl_layerMap_eq, section3_refl_layerMap_eq,
        (odd_two_mul_add_one j).neg_one_pow, he.neg_one_pow, hs,
        section3ReflShift, section3ReflShift]
      congr 2
      push_cast
      ring
    rw [section3ReflSum, h4]
    rw [section3_refl_alt_sum_bot (fun k => φ (section3ReflLayerMap Q r M k y)) hf (2 * M)]
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hrM : 0 ≤ r * M := mul_nonneg hr.le hMr
    have h0 : φ (section3ReflLayerMap Q r M 0 y) = 0 := by
      apply hφ0
      have hv : (Q (section3ReflLayerMap Q r M 0 y)).snd = -r - 4 * r * M := by
        rw [section3_refl_layerMap_snd, hs, section3ReflShift]
        push_cast
        ring
      rw [hv, abs_of_neg (by nlinarith : -r - 4 * r * M < 0)]
      linarith
    have h1 : φ (section3ReflLayerMap Q r M (2 * (2 * M)) y) = 0 := by
      apply hφ0
      have hv : (Q (section3ReflLayerMap Q r M (2 * (2 * M)) y)).snd = 4 * r * M - r := by
        rw [section3_refl_layerMap_snd, hs, section3ReflShift,
          (even_two_mul (2 * M)).neg_one_pow]
        push_cast
        ring
      rw [hv, abs_of_pos (by linarith : 0 < 4 * r * M - r)]
      linarith
    simp only [h0, h1, sub_self]

end Tests

end PaperFormalization.Internal
