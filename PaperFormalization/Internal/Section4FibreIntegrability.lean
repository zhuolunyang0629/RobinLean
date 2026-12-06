module

public import PaperFormalization.Internal.Section4FibreMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.NormNum

/-! # Fubini integrability of Section 4 fibres

An L² function and tangential field on the open cylinder have integrable
vertical slices for almost every tangential point.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace PaperFormalization.Internal

theorem ae_integrable_fibres_of_memLp
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε : ℝ} (_hR : 0 < R) (_hε : 0 < ε)
    (V : E n → ℝ) (DV : E n → E n)
    (hV : MemLp V 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)),
      IntegrableOn (fun z : ℝ => V (Q.symm (WithLp.toLp 2 (t, z))))
        (Set.Ioo (-ε) ε) volume ∧
      IntegrableOn (fun z : ℝ =>
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst)
        (Set.Ioo (-ε) ε) volume := by
  let B : Set (E (n - 1)) := Metric.ball 0 R
  let I : Set ℝ := Set.Ioo (-ε) ε
  let C : Set (E (n - 1) × ℝ) := B ×ˢ I
  let μB : Measure (E (n - 1)) := volume.restrict B
  let μI : Measure ℝ := volume.restrict I
  let e := fibreCoordinateEquiv Q
  have hB : MeasurableSet B := by
    dsimp [B]
    exact Metric.isOpen_ball.measurableSet
  have hI : MeasurableSet I := by
    dsimp [I]
    exact measurableSet_Ioo
  have hC : MeasurableSet C := hB.prod hI
  have hV0 : MemLp (fun p : E (n - 1) × ℝ => V (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    rw [← fibreCylinder_preimage Q R ε] at hV
    apply (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => V (e.symm p))).2
    simpa [Function.comp_def, e] using hV
  have hVprod : MemLp (fun p : E (n - 1) × ℝ => V (e.symm p)) 2 (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hV0
  have hDV0 : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    rw [← fibreCylinder_preimage Q R ε] at hDV
    apply (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => DV (e.symm p))).2
    simpa [Function.comp_def, e] using hDV
  have hDVprod : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2 (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hDV0
  haveI : IsFiniteMeasure μB := by
    dsimp [μB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μI := by
    dsimp [μI, I]
    infer_instance
  have hVfib : ∀ᵐ t ∂μB,
      Integrable (fun z : ℝ => V (e.symm (t, z))) μI := by
    have hVint : Integrable (fun p : E (n - 1) × ℝ => V (e.symm p)) (μB.prod μI) :=
      hVprod.integrable (by norm_num)
    simpa [Function.comp_def] using hVint.prod_right_ae
  have hQDVprod : MemLp (fun p : E (n - 1) × ℝ => Q (DV (e.symm p))) 2
      (μB.prod μI) := by
    exact hDVprod.continuousLinearMap_comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hPfib : ∀ᵐ t ∂μB,
      Integrable (fun z : ℝ => (Q (DV (e.symm (t, z)))).fst) μI := by
    have hPint : Integrable (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).fst)
        (μB.prod μI) := by
      have h := hQDVprod.prodLp_fst
      exact h.integrable (by norm_num)
    simpa [Function.comp_def] using hPint.prod_right_ae
  filter_upwards [hVfib, hPfib] with t htV htP
  constructor
  · simpa [IntegrableOn, μI, I, e, fibreCoordinateEquiv] using htV
  · simpa [IntegrableOn, μI, I, e, fibreCoordinateEquiv] using htP


end PaperFormalization.Internal
