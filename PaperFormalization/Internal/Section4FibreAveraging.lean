module

public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section4FibreIntegrability
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # Vertical averages in the Section 4 fibre chart

L² data on the product cylinder has L² vertical averages. The vector-valued
case is proved coordinatewise, which keeps the EuclideanSpace measurable
structure aligned with the ambient volume measure.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

theorem memLp_integral_prod_left_of_memLp_two
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α × β → F} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x, y) ∂ν) 2 μ := by
  let g : α → F := fun x => ∫ y, f (x, y) ∂ν
  let H : α → ℝ := fun x => ∫ y, ‖f (x, y)‖ ^ 2 ∂ν
  have hsq : Integrable (fun p : α × β => ‖f p‖ ^ 2) (μ.prod ν) :=
    hf.integrable_norm_pow (by norm_num)
  have hfi : Integrable f (μ.prod ν) := hf.integrable (by norm_num)
  have hH : Integrable H μ := by
    exact hsq.integral_prod_left
  have hg : Integrable g μ := by
    exact hfi.integral_prod_left
  have hsqSlice : ∀ᵐ x ∂μ,
      Integrable (fun y => ‖f (x, y)‖ ^ 2) ν := hsq.prod_right_ae
  have hfSlice : ∀ᵐ x ∂μ,
      Integrable (fun y => f (x, y)) ν := hfi.prod_right_ae
  have hpoint (x : α)
      (hfx : Integrable (fun y => f (x, y)) ν)
      (hsx : Integrable (fun y => ‖f (x, y)‖ ^ 2) ν) :
      ‖g x‖ ^ 2 ≤ ν.real Set.univ * H x := by
    have hnormLp : MemLp (fun y => ‖f (x, y)‖) 2 ν :=
      (memLp_two_iff_integrable_sq hfx.aestronglyMeasurable.norm).2 hsx
    have hone : Integrable (fun _ : β => (1 : ℝ) ^ 2) ν := integrable_const _
    have honeLp : MemLp (fun _ : β => (1 : ℝ)) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hone
    have hnormLp' : MemLp (fun y => ‖f (x, y)‖) (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using hnormLp
    have honeLp' : MemLp (fun _ : β => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := by
      simpa using honeLp
    have hpq : (2 : ℝ).HolderConjugate 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := 2) (q := 2) hpq
      (Filter.Eventually.of_forall fun _ : β => show 0 ≤ (1 : ℝ) by norm_num)
      (Filter.Eventually.of_forall fun y : β => norm_nonneg (f (x, y)))
      honeLp' hnormLp'
    have hholder' :
        (∫ y, ‖f (x, y)‖ ∂ν) ≤
          Real.sqrt (ν.real Set.univ) *
            Real.sqrt (∫ y, ‖f (x, y)‖ ^ 2 ∂ν) := by
      simpa [Real.sqrt_eq_rpow] using hholder
    have hA : 0 ≤ ∫ y, ‖f (x, y)‖ ∂ν :=
      integral_nonneg (fun y => norm_nonneg (f (x, y)))
    have hE : 0 ≤ ∫ y, ‖f (x, y)‖ ^ 2 ∂ν :=
      integral_nonneg (fun y => sq_nonneg ‖f (x, y)‖)
    have hm : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
    have hsqHolder :
        (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 ≤
          ν.real Set.univ * (∫ y, ‖f (x, y)‖ ^ 2 ∂ν) := by
      have h := (sq_le_sq₀ hA (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hholder'
      rw [mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hE] at h
      exact h
    have hnormInt := norm_integral_le_integral_norm (μ := ν) (fun y : β => f (x, y))
    have hnormSq :
        ‖∫ y, f (x, y) ∂ν‖ ^ 2 ≤ (∫ y, ‖f (x, y)‖ ∂ν) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hA).2 hnormInt
    simpa [g, H] using hnormSq.trans hsqHolder
  have hpointAE : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ ν.real Set.univ * H x := by
    filter_upwards [hfSlice, hsqSlice] with x hfx hsx
    exact hpoint x hfx hsx
  have hHscaled : Integrable (fun x => ν.real Set.univ * H x) μ :=
    hH.const_mul (ν.real Set.univ)
  have hgSqProdSM : AEStronglyMeasurable (fun x => ‖g x‖ * ‖g x‖) μ :=
    hg.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm
  have hgSqProd : Integrable (fun x => ‖g x‖ * ‖g x‖) μ :=
    hHscaled.mono' hgSqProdSM (by
      filter_upwards [hpointAE] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      simpa only [pow_two] using hx)
  have hgSq : Integrable (fun x => ‖g x‖ ^ 2) μ := by
    simpa only [pow_two] using hgSqProd
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hgSq


theorem memLp_fibreAverages_of_memLp
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε : ℝ} (_hR : 0 < R) (_hε : 0 < ε)
    (V : E n → ℝ) (DV : E n → E n)
    (hV : MemLp V 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    MemLp (fun t : E (n - 1) => (2 * ε)⁻¹ *
      (∫ z in Set.Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, z))) ∂volume))
      2 (volume.restrict (Metric.ball (0 : E (n - 1)) R)) ∧
    MemLp (fun t : E (n - 1) => (2 * ε)⁻¹ •
      (∫ z in Set.Ioo (-ε) ε,
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst ∂volume))
      2 (volume.restrict (Metric.ball (0 : E (n - 1)) R)) := by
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
  have hVY : MemLp V 2 (volume.restrict (e ⁻¹' C)) := by
    rw [fibreCylinder_preimage Q R ε]
    exact hV
  have hV0 : MemLp (fun p : E (n - 1) × ℝ => V (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    apply (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => V (e.symm p))).2
    simpa [Function.comp_def, e] using hVY
  have hVprod : MemLp (fun p : E (n - 1) × ℝ => V (e.symm p)) 2 (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hV0
  have hDVY : MemLp DV 2 (volume.restrict (e ⁻¹' C)) := by
    rw [fibreCylinder_preimage Q R ε]
    exact hDV
  have hDV0 : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    apply (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => DV (e.symm p))).2
    simpa [Function.comp_def, e] using hDVY
  have hDVprod : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2 (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hDV0
  haveI : IsFiniteMeasure μB := by
    dsimp [μB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI : IsFiniteMeasure μI := by
    dsimp [μI, I]
    infer_instance
  have hVavg : MemLp
      (fun t : E (n - 1) => ∫ z, V (e.symm (t, z)) ∂μI) 2 μB :=
    memLp_integral_prod_left_of_memLp_two hVprod
  have hQDVprod : MemLp
      (fun p : E (n - 1) × ℝ => Q (DV (e.symm p))) 2 (μB.prod μI) :=
    hDVprod.continuousLinearMap_comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hPprod : MemLp
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).fst) 2 (μB.prod μI) :=
    hQDVprod.prodLp_fst
  have hPcoord : ∀ i : Fin (n - 1), MemLp
      (fun t : E (n - 1) => ∫ z, ((Q (DV (e.symm (t, z)))).fst i) ∂μI)
      2 μB := fun i =>
    memLp_integral_prod_left_of_memLp_two (hPprod.eval_piLp i)
  have hPint : Integrable
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).fst) (μB.prod μI) :=
    hPprod.integrable (by norm_num)
  have hPfib : ∀ᵐ t ∂μB,
      Integrable (fun z : ℝ => (Q (DV (e.symm (t, z)))).fst) μI := by
    simpa [Function.comp_def] using hPint.prod_right_ae
  constructor
  · simpa [μB, μI, I, e, fibreCoordinateEquiv] using
      hVavg.const_mul ((2 * ε)⁻¹)
  · apply MemLp.of_eval_piLp
    intro i
    have hcoord := (hPcoord i).const_mul ((2 * ε)⁻¹)
    apply (memLp_congr_ae (μ := μB) ?_).1 hcoord
    filter_upwards [hPfib] with t ht
    have heval := MeasureTheory.eval_integral_piLp ht.eval_piLp i
    calc
      (2 * ε)⁻¹ *
          (∫ z : ℝ, ((Q (DV (e.symm (t, z)))).fst i) ∂μI) =
        (2 * ε)⁻¹ *
          ((∫ z : ℝ, (Q (DV (e.symm (t, z)))).fst ∂μI) i) := by rw [← heval]
      _ = ((2 * ε)⁻¹ •
          ∫ z in Set.Ioo (-ε) ε,
            (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst ∂volume) i := by
        simp [μI, I, e, fibreCoordinateEquiv]


end PaperFormalization.Internal
