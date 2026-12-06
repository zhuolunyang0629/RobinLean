module

public import PaperFormalization.Internal.Section3PeriodicReflectionH1
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

/-! # R1 (`section3_periodic_reflection`): even `4r`-periodic folding in the `Q`-vertical coordinate
preserves H¹ and the Neumann-form weak equation. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Final

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- R1 with the statement's `let`s unfolded into named definitions. -/
theorem section3_refl_main {ρ r H : ℝ} (hr : 0 < r) (hrH : r ≤ H)
    (Pₒ Cₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hP : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < r})
    (hC : (Cₒ : Set (EuclideanSpace ℝ (Fin n))) = {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < H})
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (Dw Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : Sobolev.has_weak_gradient_on Pₒ w Dw)
    (hwL : MemLp w 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hDL : MemLp Dw 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hΦL : MemLp Φ 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hsL : MemLp s₀ 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (heq : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < ρ} →
      ∫ z in (Pₒ : Set (EuclideanSpace ℝ (Fin n))), (fderiv ℝ ζ z) (Φ z) =
        ∫ z in (Pₒ : Set (EuclideanSpace ℝ (Fin n))), s₀ z * ζ z) :
    Sobolev.has_weak_gradient_on Cₒ (fun z => w (section3ReflFold Q r z))
      (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
        (Dw (section3ReflFold Q r z))) ∧
    MemLp (fun z => w (section3ReflFold Q r z)) 2
      (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))) ∧
    MemLp (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
        (Dw (section3ReflFold Q r z))) 2
      (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ (Cₒ : Set (EuclideanSpace ℝ (Fin n))) →
      ∫ z in (Cₒ : Set (EuclideanSpace ℝ (Fin n))),
          (fderiv ℝ ζ z) (section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
            (Φ (section3ReflFold Q r z))) =
        ∫ z in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), s₀ (section3ReflFold Q r z) * ζ z := by
  obtain ⟨M, hM'⟩ := exists_nat_ge ((H + r) / (4 * r))
  have h4r : 0 < 4 * r := by positivity
  have hM : H + r ≤ 4 * r * M := by
    rw [div_le_iff₀ h4r] at hM'
    linarith
  have hH : 0 < H := lt_of_lt_of_le hr hrH
  have hPbox : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 r := by
    rw [hP, section3_refl_box_zero]
  have hCbox : (Cₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 H := by
    rw [hC, section3_refl_box_zero]
  have hPmeas : MeasurableSet (section3ReflBox Q ρ 0 r) :=
    (section3_refl_isOpen_box Q ρ 0 r).measurableSet
  have hlayer : ∀ k, ∀ y ∈ section3ReflBox Q ρ 0 r,
      section3ReflFold Q r (section3ReflLayerMap Q r M k y) = y ∧
        section3ReflSigma r (Q (section3ReflLayerMap Q r M k y)).snd = (-1 : ℝ) ^ k := by
    intro k y hy
    have hy' : |(Q y).snd| < r := by
      have := hy.2
      rwa [sub_zero] at this
    exact section3_refl_fold_layer Q hr M k hy'
  have hwP : MemLp w 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hPbox ▸ hwL
  have hDP : MemLp Dw 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hPbox ▸ hDL
  have hΦP : MemLp Φ 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hPbox ▸ hΦL
  have hsP : MemLp s₀ 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hPbox ▸ hsL
  have : IsFiniteMeasure (volume.restrict (section3ReflBox Q ρ 0 r)) :=
    isFiniteMeasure_restrict.mpr (section3_refl_box_volume_lt_top Q hr).ne
  have hwC : MemLp (fun z => w (section3ReflFold Q r z)) 2
      (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [hCbox]
    apply section3_refl_memLp_column Q hr hM
    intro k _
    apply MemLp.ae_eq (hf_Lp := hwP)
    filter_upwards [ae_restrict_mem hPmeas] with y hy
    rw [(hlayer k y hy).1]
  have hGC : MemLp (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
      (Dw (section3ReflFold Q r z))) 2 (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [hCbox]
    apply section3_refl_memLp_column Q hr hM
    intro k _
    apply MemLp.ae_eq (hf_Lp := hDP.continuousLinearMap_comp
      ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    filter_upwards [ae_restrict_mem hPmeas] with y hy
    obtain ⟨h1, h2⟩ := hlayer k y hy
    rw [h1, h2, section3_refl_flipBy_layer]
    try rfl
  refine ⟨section3_refl_weak_gradient Q hr hH hM Pₒ Cₒ hPbox hCbox hw hwL hDL hwC hGC,
    hwC, hGC, ?_⟩
  intro ζ hζ hcζ hsζ
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hζs : tsupport ζ ⊆ section3ReflBox Q ρ 0 H := hCbox ▸ hsζ
  have hζA : tsupport ζ ⊆ {z | ‖(Q z).fst‖ < ρ} := fun z hz => (hζs hz).1
  obtain ⟨Bζ, hBζ⟩ := (hζ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcζ.fderiv ℝ)
  have hΦi : Integrable Φ (volume.restrict (section3ReflBox Q ρ 0 r)) := hΦP.integrable one_le_two
  have hsi : Integrable s₀ (volume.restrict (section3ReflBox Q ρ 0 r)) := hsP.integrable one_le_two
  have hAi : ∀ k, Integrable (fun y => fderiv ℝ ζ (section3ReflLayerMap Q r M k y)
      (section3ReflIso Q k (Φ y))) (volume.restrict (section3ReflBox Q ρ 0 r)) := fun k =>
    section3_refl_apply_integrable
      ((hζ1.continuous_fderiv one_ne_zero).comp (section3ReflLayerHomeo Q r M k).continuous)
      (fun y => hBζ _)
      ((hΦP.continuousLinearMap_comp ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).integrable one_le_two)
  have hBi : ∀ k, Integrable (fun y => s₀ y * ζ (section3ReflLayerMap Q r M k y))
      (volume.restrict (section3ReflBox Q ρ 0 r)) := fun k =>
    hsi.mul_of_top_left (section3_refl_layer_memLp_top Q r M k hζ.continuous hcζ)
  have hL : ∫ z in (Cₒ : Set (EuclideanSpace ℝ (Fin n))),
      (fderiv ℝ ζ z) (section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
        (Φ (section3ReflFold Q r z))) =
      ∑ k ∈ Finset.range (4 * M), ∫ y in section3ReflBox Q ρ 0 r,
        fderiv ℝ ζ (section3ReflLayerMap Q r M k y) (section3ReflIso Q k (Φ y)) := by
    rw [hCbox, section3_refl_integral_column Q hr hM]
    · refine Finset.sum_congr rfl (fun k _ => setIntegral_congr_fun hPmeas (fun y hy => ?_))
      obtain ⟨h1, h2⟩ := hlayer k y hy
      simp only [h1, h2, section3_refl_flipBy_layer]
    · intro z hz
      have hzt : z ∉ tsupport ζ := fun h => hz (hζs h)
      rw [fderiv_of_notMem_tsupport ℝ hzt, ContinuousLinearMap.zero_apply]
    · intro k _
      refine (hAi k).congr ?_
      filter_upwards [ae_restrict_mem hPmeas] with y hy
      obtain ⟨h1, h2⟩ := hlayer k y hy
      rw [h1, h2, section3_refl_flipBy_layer]
  have hR : ∫ z in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), s₀ (section3ReflFold Q r z) * ζ z =
      ∑ k ∈ Finset.range (4 * M), ∫ y in section3ReflBox Q ρ 0 r,
        s₀ y * ζ (section3ReflLayerMap Q r M k y) := by
    rw [hCbox, section3_refl_integral_column Q hr hM]
    · refine Finset.sum_congr rfl (fun k _ => setIntegral_congr_fun hPmeas (fun y hy => ?_))
      simp only [(hlayer k y hy).1]
    · intro z hz
      have hzt : z ∉ tsupport ζ := fun h => hz (hζs h)
      rw [image_eq_zero_of_notMem_tsupport hzt, mul_zero]
    · intro k _
      refine (hBi k).congr ?_
      filter_upwards [ae_restrict_mem hPmeas] with y hy
      rw [(hlayer k y hy).1]
  have hZ := heq (section3ReflSum Q r M (fun _ => 1) ζ)
    (section3_refl_sum_contDiff Q r M (fun _ => 1) hζ)
    (section3_refl_sum_hasCompactSupport Q r M (fun _ => 1) hcζ)
    (section3_refl_sum_tsupport Q M (fun _ => 1) hζA)
  rw [hPbox] at hZ
  have h1 : ∀ y, ∑ k ∈ Finset.range (4 * M),
      fderiv ℝ ζ (section3ReflLayerMap Q r M k y) (section3ReflIso Q k (Φ y)) =
      fderiv ℝ (section3ReflSum Q r M (fun _ => 1) ζ) y (Φ y) := by
    intro y
    rw [section3_refl_sum_fderiv Q r M _ hζ1]
    simp only [one_mul]
  have h2 : ∀ y, ∑ k ∈ Finset.range (4 * M), s₀ y * ζ (section3ReflLayerMap Q r M k y) =
      s₀ y * section3ReflSum Q r M (fun _ => 1) ζ y := by
    intro y
    simp only [section3ReflSum, one_mul, Finset.mul_sum]
  rw [hL, hR, ← integral_finsetSum _ (fun k _ => hAi k),
    ← integral_finsetSum _ (fun k _ => hBi k)]
  simp only [h1, h2]
  exact hZ

end Final

end PaperFormalization.Internal
