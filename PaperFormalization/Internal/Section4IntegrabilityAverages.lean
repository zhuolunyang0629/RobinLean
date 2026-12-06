module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

import all PaperFormalization.Internal.Section4BoundsGeometry

/-! L² vertical absolute and cross-term averages, with a normalized cross-average bound. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal
theorem memLp_vertical_abs_and_cross_averages
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε c₁ c₂ : ℝ} (_hR : 0 < R) (hε : 0 < ε) (_hc₂ : 0 < c₂)
    (σ : ℝ≥0) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (DV : E n → E n)
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    MemLp (fun t : E (n - 1) => (2 * ε)⁻¹ *
        (∫ z in Set.Ioo (-ε) ε,
          |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|))
      2 (volume.restrict (Metric.ball (0 : E (n - 1)) R)) ∧
    MemLp (fun t : E (n - 1) => (2 * ε)⁻¹ •
        (∫ z in Set.Ioo (-ε) ε,
          (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd •
            section4BoundsCrossTerm ε h t z))
      2 (volume.restrict (Metric.ball (0 : E (n - 1)) R)) := by
  let B : Set (E (n - 1)) := Metric.ball 0 R
  let I : Set ℝ := Set.Ioo (-ε) ε
  let C : Set (E (n - 1) × ℝ) := B ×ˢ I
  let μB : Measure (E (n - 1)) := volume.restrict B
  let μI : Measure ℝ := volume.restrict I
  let e := fibreCoordinateEquiv Q
  let cfun : E (n - 1) × ℝ → E (n - 1) := fun p =>
    section4BoundsCrossTerm ε h p.1 p.2
  have hB : MeasurableSet B := by dsimp [B]; exact Metric.isOpen_ball.measurableSet
  have hI : MeasurableSet I := by dsimp [I]; exact measurableSet_Ioo
  have hC : MeasurableSet C := hB.prod hI
  have hDV0 : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    rw [← fibreCylinder_preimage Q R ε] at hDV
    exact (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => DV (e.symm p))).2 (by
        simpa [Function.comp_def, e] using hDV)
  have hDVprod : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hDV0
  have : IsFiniteMeasure μB := by
    dsimp [μB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure μI := by
    dsimp [μI, I]
    infer_instance
  have hQDVprod : MemLp (fun p : E (n - 1) × ℝ => Q (DV (e.symm p))) 2
      (μB.prod μI) :=
    hDVprod.continuousLinearMap_comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hDprod : MemLp
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).snd) 2 (μB.prod μI) :=
    hQDVprod.prodLp_snd
  have hAbsprod : MemLp
      (fun p : E (n - 1) × ℝ => |(Q (DV (e.symm p))).snd|) 2 (μB.prod μI) := by
    simpa [Real.norm_eq_abs] using hDprod.norm
  have hAbsAvg := memLp_integral_prod_left_of_memLp_two hAbsprod
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : E (n - 1) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  have hgrad0 : ContinuousOn (gradient (h 0).val) B := by
    have hd := (h 0).property.fderiv_of_isOpen (m := (1 : WithTop ℕ∞)) Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    change ContinuousOn
      ((InnerProductSpace.toDual ℝ (E (n - 1))).symm ∘ fderiv ℝ (h 0).val) B
    exact (InnerProductSpace.toDual ℝ (E (n - 1))).symm.continuous.comp_continuousOn
      hd.continuousOn
  have hgrad1 : ContinuousOn (gradient (h 1).val) B := by
    have hd := (h 1).property.fderiv_of_isOpen (m := (1 : WithTop ℕ∞)) Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    change ContinuousOn
      ((InnerProductSpace.toDual ℝ (E (n - 1))).symm ∘ fderiv ℝ (h 1).val) B
    exact (InnerProductSpace.toDual ℝ (E (n - 1))).symm.continuous.comp_continuousOn
      hd.continuousOn
  have hgrad0C : ContinuousOn (fun p : E (n - 1) × ℝ => gradient (h 0).val p.1) C :=
    hgrad0.comp continuousOn_fst (fun p hp => hp.1)
  have hgrad1C : ContinuousOn (fun p : E (n - 1) × ℝ => gradient (h 1).val p.1) C :=
    hgrad1.comp continuousOn_fst (fun p hp => hp.1)
  have hccont : ContinuousOn cfun C := by
    dsimp only [cfun]
    simp only [section4BoundsCrossTerm]
    have hfirst : ContinuousOn
        (fun p : E (n - 1) × ℝ => (-2 * ε) • gradient (h 1).val p.1) C :=
      hgrad1C.const_smul (-2 * ε)
    have hsecond : ContinuousOn
        (fun p : E (n - 1) × ℝ => (p.2 + ε) •
          (gradient (h 0).val p.1 - gradient (h 1).val p.1)) C :=
      (continuousOn_snd.add continuousOn_const).smul (hgrad0C.sub hgrad1C)
    exact hfirst.sub hsecond
  have hcrossBound : ∀ p ∈ C,
      ‖cfun p‖ ≤ 2 * (M 0 + M 1) * ε * R := by
    intro p hp
    have hcross := section4_bounds_cross_term_bound σ M hM h hNorm hjet hp.1
      ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have ht : ‖p.1‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hp.1
    calc
      ‖cfun p‖ ≤ 2 * (M 0 + M 1) * ε * ‖p.1‖ := by simpa [cfun] using hcross
      _ ≤ 2 * (M 0 + M 1) * ε * R :=
        mul_le_mul_of_nonneg_left (le_of_lt ht)
          (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hM 0) (hM 1))) hε.le)
  have hcSM : AEStronglyMeasurable cfun (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hccont.aestronglyMeasurable hC
  have hcTop : MemLp cfun ∞ (μB.prod μI) :=
    MemLp.of_bound hcSM (2 * (M 0 + M 1) * ε * R) (by
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hC] with p hp
      exact hcrossBound p hp)
  have hVecprod : MemLp
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).snd • cfun p)
      2 (μB.prod μI) := hDprod.smul hcTop
  have hVecCoord : ∀ i : Fin (n - 1), MemLp
      (fun t : E (n - 1) => ∫ z : ℝ,
        (((Q (DV (e.symm (t, z)))).snd) • cfun (t, z)) i ∂μI) 2 μB :=
    fun i => memLp_integral_prod_left_of_memLp_two (hVecprod.eval_piLp i)
  have hVecInt : Integrable
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).snd • cfun p)
      (μB.prod μI) := hVecprod.integrable (by norm_num)
  have hVecFib : ∀ᵐ t ∂μB,
      Integrable (fun z : ℝ =>
        (Q (DV (e.symm (t, z)))).snd • cfun (t, z)) μI := by
    simpa [Function.comp_def] using hVecInt.prod_right_ae
  constructor
  · simpa [μB, μI, I, e, fibreCoordinateEquiv, Function.comp_def] using
      hAbsAvg.const_mul ((2 * ε)⁻¹)
  · apply MemLp.of_eval_piLp
    intro i
    have hcoord := (hVecCoord i).const_mul ((2 * ε)⁻¹)
    apply (memLp_congr_ae (μ := μB) ?_).1 hcoord
    filter_upwards [hVecFib] with t ht
    have heval := MeasureTheory.eval_integral_piLp ht.eval_piLp i
    calc
      (2 * ε)⁻¹ *
          (∫ z : ℝ,
            (((Q (DV (e.symm (t, z)))).snd) • cfun (t, z)) i ∂μI) =
        (2 * ε)⁻¹ *
          ((∫ z : ℝ,
            (Q (DV (e.symm (t, z)))).snd • cfun (t, z) ∂μI) i) := by
          rw [← heval]
      _ = ((2 * ε)⁻¹ •
          ∫ z in Set.Ioo (-ε) ε,
            (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd •
              section4BoundsCrossTerm ε h t z) i := by
          simp [μI, I, e, fibreCoordinateEquiv, cfun,
            section4BoundsCrossTerm]

theorem normalized_cross_average_bound
    {d : ℕ} {R ε : ℝ} (hε : 0 < ε) (σ : ℝ≥0)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    (dval : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hAbs : IntegrableOn (fun z => |dval t z|) (Set.Ioo (-ε) ε))
    (hVec : IntegrableOn
      (fun z => dval t z • section4BoundsCrossTerm ε h t z) (Set.Ioo (-ε) ε)) :
    ‖(2 * ε)⁻¹ •
      (∫ z in Set.Ioo (-ε) ε,
        dval t z • section4BoundsCrossTerm ε h t z)‖ ≤
      2 * (M 0 + M 1) * ε * R *
        ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dval t z|)) := by
  let I : Set ℝ := Set.Ioo (-ε) ε
  let J : ℝ := ∫ z in I, |dval t z|
  let K : ℝ := 2 * (M 0 + M 1) * ε * ‖t‖
  have hInv : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
  have hAbsInt : Integrable (fun z => |dval t z|) (volume.restrict I) := by
    simpa [I] using hAbs.integrable
  have hVecInt : Integrable
      (fun z => dval t z • section4BoundsCrossTerm ε h t z) (volume.restrict I) := by
    simpa [I] using hVec.integrable
  have hnormInt : Integrable
      (fun z => ‖dval t z • section4BoundsCrossTerm ε h t z‖) (volume.restrict I) :=
    hVecInt.norm
  have hmajorInt : Integrable (fun z => |dval t z| * K) (volume.restrict I) := by
    simpa [mul_comm] using hAbsInt.const_mul K
  have hc {z : ℝ} (hz : z ∈ Set.Icc (-ε) ε) :
      ‖section4BoundsCrossTerm ε h t z‖ ≤
        2 * (M 0 + M 1) * ε * ‖t‖ :=
    section4_bounds_cross_term_bound σ M hM h hNorm hjet ht hz
  have hpoint : ∀ᵐ z ∂(volume.restrict I),
      ‖dval t z • section4BoundsCrossTerm ε h t z‖ ≤ |dval t z| * K := by
    filter_upwards [ae_restrict_mem (by simp [I] : MeasurableSet I)] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    have hz' : z ∈ Set.Icc (-ε) ε := ⟨hz.1.le, hz.2.le⟩
    exact mul_le_mul_of_nonneg_left (hc hz') (abs_nonneg _)
  have hmono := integral_mono_ae hnormInt hmajorInt hpoint
  have hmajorEq : (∫ z in I, |dval t z| * K) = K * J := by
    simp [J, integral_mul_const, mul_comm]
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall (fun z => abs_nonneg (dval t z))
  have hvector :
      ‖∫ z in I, dval t z • section4BoundsCrossTerm ε h t z‖ ≤ K * J := by
    calc
      _ ≤ ∫ z in I,
          ‖dval t z • section4BoundsCrossTerm ε h t z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in I, |dval t z| * K := hmono
      _ = K * J := hmajorEq
  have hcoef : 0 ≤ 2 * (M 0 + M 1) * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hM 0) (hM 1))) hε.le
  have havg : 0 ≤ (2 * ε)⁻¹ * J := mul_nonneg (le_of_lt hInv) hJ
  calc
    _ = (2 * ε)⁻¹ *
        ‖∫ z in I, dval t z • section4BoundsCrossTerm ε h t z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hInv]
    _ ≤ (2 * ε)⁻¹ * (K * J) :=
      mul_le_mul_of_nonneg_left hvector (le_of_lt hInv)
    _ = 2 * (M 0 + M 1) * ε * ‖t‖ * ((2 * ε)⁻¹ * J) := by
      dsimp [K]
      ring
    _ ≤ 2 * (M 0 + M 1) * ε * R * ((2 * ε)⁻¹ * J) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_lt (by
          simpa [Metric.mem_ball, dist_zero_right] using ht)) hcoef) havg

end PaperFormalization.Internal

end
