module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.Section4FibreWeakSlicing
public import PaperFormalization.Internal.Section4FibrePrimitive
public import PaperFormalization.Internal.Section4FibreAverageBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # Section 4 fibre AbsoluteContinuity

The original cylinder L2 and weak-gradient hypotheses give almost every fibre a
continuous FTC representative with both endpoint-to-average comparison bounds.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem ae_continuous_fibre_representative_of_memLp
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε : ℝ} (_hR : 0 < R) (hε : 0 < ε)
    (V : E n → ℝ) (DV : E n → E n)
    (hV : MemLp V 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (Y : Opens (E n))
    (hY : (Y : Set _) = {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})
    (hw : Sobolev.has_weak_gradient_on Y V DV) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      IntegrableOn (fun z => |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|) (Ioo (-ε) ε) ∧
      ∃ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-ε) ε)] (fun z => V (Q.symm (WithLp.toLp 2 (t, z)))) ∧
        ContinuousOn w (Icc (-ε) ε) ∧
        (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
          w z₂ - w z₁ =
            ∫ z in z₁..z₂, (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd) ∧
        (∀ z ∈ Icc (-ε) ε,
          |w z - (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, s))))| ≤
            ∫ s in Ioo (-ε) ε, |(Q (DV (Q.symm (WithLp.toLp 2 (t, s))))).snd|) ∧
        (∀ z ∈ Icc (-ε) ε,
          ENNReal.ofReal |w z - (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, s))))| ≤
            ENNReal.ofReal (2 * ε) *
              eLpNorm (fun s => (Q (DV (Q.symm (WithLp.toLp 2 (t, s))))).snd)
                ∞ (volume.restrict (Ioo (-ε) ε))) := by
  let B : Opens (E (n - 1)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let I : Opens ℝ := ⟨Ioo (-ε) ε, isOpen_Ioo⟩
  let μ : Measure (E (n - 1)) := volume.restrict (B : Set _)
  let ν : Measure ℝ := volume.restrict (I : Set _)
  let v : E (n - 1) × ℝ → ℝ := fun p => V (Q.symm (WithLp.toLp 2 p))
  let d : E (n - 1) × ℝ → ℝ := fun p => (Q (DV (Q.symm (WithLp.toLp 2 p)))).snd
  have hYe : Y = fibreCylinder Q B I := by
    apply Opens.ext
    exact hY.trans (fibreCylinder_preimage Q R ε).symm
  rw [hYe] at hw
  have hC : MeasurableSet ((B : Set (E (n - 1))) ×ˢ (I : Set ℝ)) :=
    B.isOpen.measurableSet.prod I.isOpen.measurableSet
  have hVprod : MemLp v 2 (μ.prod ν) := by
    rw [Measure.prod_restrict]
    apply (memLp_fibreCoordinateEquiv_iff Q hC v).2
    simp only [B, I, Opens.coe_mk]
    rw [fibreCylinder_preimage]
    simpa [v, Function.comp_def, fibreCoordinateEquiv] using hV
  have hDVprod : MemLp
      (fun p : E (n - 1) × ℝ => DV (Q.symm (WithLp.toLp 2 p))) 2 (μ.prod ν) := by
    rw [Measure.prod_restrict]
    apply (memLp_fibreCoordinateEquiv_iff Q hC _).2
    simp only [B, I, Opens.coe_mk]
    rw [fibreCylinder_preimage]
    simpa [Function.comp_def, fibreCoordinateEquiv] using hDV
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := by dsimp [ν, I]; infer_instance
  have hv : Integrable v (μ.prod ν) := hVprod.integrable (by norm_num)
  have hd : Integrable d (μ.prod ν) := by
    exact (hDVprod.continuousLinearMap_comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).prodLp_snd.integrable (by norm_num)
  have hslice := ae_interval_weak_derivative_of_product_tests B (-ε) ε hv hd
    (fun ψ η => by
      have h := fibreProductTest_weak_vertical Q hw ψ η
      simpa only [Measure.prod_restrict, I, v, d, Opens.coe_mk] using h)
  filter_upwards [hslice] with t ht
  rcases ht with ⟨hvt, hdt, htw⟩
  refine ⟨hdt.abs, ?_⟩
  refine (exists_continuous_representative_of_interval_weak_derivative
    (by linarith only [hε]) hvt hdt ?_).imp ?_
  · intro η
    have h := htw η
    have hi₁ : IntegrableOn (fun z =>
        (TestFunction.lineDerivCLM ℝ 1 η : TestFunction I ℝ ⊤) z * v (t, z)) (Ioo (-ε) ε) :=
      hvt.mul_of_top_right (TestFunction.lineDerivCLM ℝ 1 η : TestFunction I ℝ ⊤).memLp_top
    have hi₂ : IntegrableOn (fun z => η z * d (t, z)) (Ioo (-ε) ε) :=
      hdt.mul_of_top_right η.memLp_top
    rw [integral_add hi₁ hi₂] at h
    linarith only [h]
  · intro w h
    exact ⟨h.1, h.2.1, h.2.2,
      interval_representative_average_bound hε hvt hdt h.1 h.2.1 h.2.2,
      interval_representative_average_bound_ennreal hε hvt hdt h.1 h.2.1 h.2.2⟩

end PaperFormalization.Internal
