module

public import PaperFormalization.Internal.Section5AffineBridgeLeibniz
public import PaperFormalization.Internal.Section5AffineBridgeCutoff
public import PaperFormalization.Internal.Section5AffineBridgeWall
public import PaperFormalization.Internal.Section5AffineBridgeFubini
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Green identity on the region between two graphs

Fubini, the Leibniz rule and the cutoff argument give the face formula for a constant vector field.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Assembly

theorem section5AffineBridge_intOn_of_bdd {d : ℕ} {R c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (ball 0 R)) (hc : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |f t| ≤ c) :
    IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  Integrable.of_bound (hf.aestronglyMeasurable measurableSet_ball) c
    ((ae_restrict_iff' measurableSet_ball).mpr
      (Eventually.of_forall fun t ht => by simpa [Real.norm_eq_abs] using hc t ht))

theorem section5AffineBridge_slab_green {d : ℕ} {R M C : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {lo hi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ContDiff ℝ 1 P)
    (hlo : ContDiffOn ℝ 1 lo (ball 0 R)) (hhi : ContDiffOn ℝ 1 hi (ball 0 R))
    (hM : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |lo t| ≤ M ∧ |hi t| ≤ M)
    (hL : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ lo t‖ ≤ C ∧ ‖fderiv ℝ hi t‖ ≤ C)
    (hlt : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, lo t < hi t)
    (hwall : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ = R → ∀ s, P (t, s) = 0)
    (b : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    ∫ p in {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ < R ∧ lo p.1 < p.2 ∧ p.2 < hi p.1},
        fderiv ℝ P p (b, β) =
      (∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (β - fderiv ℝ hi t b) * P (t, hi t)) +
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (fderiv ℝ lo t b - β) * P (t, lo t) := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 R with hB
  have hBo : IsOpen B := isOpen_ball
  have hBm : MeasurableSet B := measurableSet_ball
  have hPd : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hPc : Continuous P := hP.continuous
  have hDc : Continuous (fderiv ℝ P) := hP.continuous_fderiv one_ne_zero
  have ht₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := mem_ball_self hR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ht₀).1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hL 0 ht₀).1
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  set Cm : ℝ := max (max C₀ C₁) (max C 0) with hCm
  have hCm0 : 0 ≤ Cm := (le_max_right _ _).trans' (le_max_right _ _)
  have hbd : ∀ t ∈ B, ∀ s : ℝ, |s| ≤ M → |P (t, s)| ≤ Cm ∧ ‖fderiv ℝ P (t, s)‖ ≤ Cm := by
    intro t ht s hs
    have hmem : (t, s) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M :=
      ⟨by simpa using (mem_ball_zero_iff.mp ht).le, abs_le.mp hs⟩
    refine ⟨?_, ?_⟩
    · have := hC₀ _ hmem
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hC₁ _ hmem).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hLm : ∀ t ∈ B, ‖fderiv ℝ lo t‖ ≤ Cm ∧ ‖fderiv ℝ hi t‖ ≤ Cm := fun t ht =>
    ⟨(hL t ht).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hL t ht).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hdlo : ∀ t ∈ B, DifferentiableAt ℝ lo t := fun t ht =>
    (hlo.differentiableOn one_ne_zero t ht).differentiableAt (hBo.mem_nhds ht)
  have hdhi : ∀ t ∈ B, DifferentiableAt ℝ hi t := fun t ht =>
    (hhi.differentiableOn one_ne_zero t ht).differentiableAt (hBo.mem_nhds ht)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ∫ s in lo t..hi t, P (t, s)
  let J : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ∫ s in lo t..hi t, fderiv ℝ P (t, s) (b, 0)
  have hFd : ∀ t ∈ B, DifferentiableAt ℝ F t ∧ fderiv ℝ F t b =
      J t + P (t, hi t) * fderiv ℝ hi t b - P (t, lo t) * fderiv ℝ lo t b := by
    intro t ht
    obtain ⟨Lt, hLt, hLb⟩ := section5AffineBridge_slab_hasFDerivAt hP (hBo.mem_nhds ht) hdlo hdhi
      (fun t ht => hM t ht) (fun t ht s hs => hbd t ht s hs) hLm
    exact ⟨hLt.differentiableAt, by rw [hLt.fderiv]; exact hLb b⟩
  have hs_abs : ∀ t ∈ B, ∀ s ∈ Ι (lo t) (hi t), |s| ≤ M := by
    intro t ht s hs
    have h1 := abs_le.mp (hM t ht).1
    have h2 := abs_le.mp (hM t ht).2
    rw [Set.mem_uIoc] at hs
    rw [abs_le]
    rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> constructor <;> linarith
  have hδ : ∀ t ∈ B, |hi t - lo t| ≤ 2 * M := fun t ht => by
    have h1 := abs_le.mp (hM t ht).1
    have h2 := abs_le.mp (hM t ht).2
    rw [abs_le]; constructor <;> linarith
  have hbv : ∀ t ∈ B, ∀ v : EuclideanSpace ℝ (Fin d), |fderiv ℝ hi t v| ≤ Cm * ‖v‖ ∧
      |fderiv ℝ lo t v| ≤ Cm * ‖v‖ := by
    intro t ht v
    have h1 := (fderiv ℝ hi t).le_opNorm v
    have h2 := (fderiv ℝ lo t).le_opNorm v
    have h3 := mul_le_mul_of_nonneg_right (hLm t ht).2 (norm_nonneg v)
    have h4 := mul_le_mul_of_nonneg_right (hLm t ht).1 (norm_nonneg v)
    exact ⟨by simpa [Real.norm_eq_abs] using h1.trans h3,
      by simpa [Real.norm_eq_abs] using h2.trans h4⟩
  have hJ : ∀ t ∈ B, |J t| ≤ Cm * ‖b‖ * (2 * M) := by
    intro t ht
    have h1 : ‖J t‖ ≤ (Cm * ‖b‖) * |hi t - lo t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have := (fderiv ℝ P (t, s)).le_opNorm (b, 0)
      have h2 := (hbd t ht s (hs_abs t ht s hs)).2
      have h3 : ‖((b, 0) : EuclideanSpace ℝ (Fin d) × ℝ)‖ = ‖b‖ := by simp [Prod.norm_def]
      rw [h3] at this
      rw [Real.norm_eq_abs]
      exact this.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hδ t ht) (by positivity))
  let C₁' : ℝ := Cm * ‖b‖ * (2 * M) + Cm * (Cm * ‖b‖) + Cm * (Cm * ‖b‖)
  have hFb : ∀ t ∈ B, |fderiv ℝ F t b| ≤ C₁' := by
    intro t ht
    rw [(hFd t ht).2]
    have a1 := abs_sub (J t + P (t, hi t) * fderiv ℝ hi t b) (P (t, lo t) * fderiv ℝ lo t b)
    have a2 := abs_add_le (J t) (P (t, hi t) * fderiv ℝ hi t b)
    have b2 : |P (t, hi t) * fderiv ℝ hi t b| ≤ Cm * (Cm * ‖b‖) := by
      rw [abs_mul]
      exact mul_le_mul (hbd t ht _ (hM t ht).2).1 (hbv t ht b).1 (abs_nonneg _) hCm0
    have b3 : |P (t, lo t) * fderiv ℝ lo t b| ≤ Cm * (Cm * ‖b‖) := by
      rw [abs_mul]
      exact mul_le_mul (hbd t ht _ (hM t ht).1).1 (hbv t ht b).2 (abs_nonneg _) hCm0
    linarith [hJ t ht]
  obtain ⟨C₂, hC₂⟩ := section5AffineBridge_wall_bound (M := M) hR hP hwall
  have hwF : ∀ t ∈ B, |F t| ≤ (C₂ * (2 * M)) * (R ^ 2 - ‖t‖ ^ 2) := by
    intro t ht
    have hX := hC₂ t ht
    have hX0 : 0 ≤ C₂ * (R ^ 2 - ‖t‖ ^ 2) := (abs_nonneg _).trans (hX (lo t) (hM t ht).1)
    have h1 : ‖F t‖ ≤ (C₂ * (R ^ 2 - ‖t‖ ^ 2)) * |hi t - lo t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Real.norm_eq_abs]
      exact hX s (hs_abs t ht s hs)
    rw [Real.norm_eq_abs] at h1
    calc |F t| ≤ (C₂ * (R ^ 2 - ‖t‖ ^ 2)) * |hi t - lo t| := h1
      _ ≤ (C₂ * (R ^ 2 - ‖t‖ ^ 2)) * (2 * M) := mul_le_mul_of_nonneg_left (hδ t ht) hX0
      _ = _ := by ring
  have hzero : ∫ t in B, fderiv ℝ F t b = 0 :=
    section5AffineBridge_cutoff_integral_zero hR F b C₁' (C₂ * (2 * M))
      (fun t ht => (hFd t ht).1) hFb hwF
  set f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => fderiv ℝ P p (b, β) with hf
  have hfc : Continuous f := hDc.clm_apply continuous_const
  have h1 := section5AffineBridge_slab_fubini hlo hhi hM hlt hfc
  have hinner : ∀ t ∈ B, ∫ s in lo t..hi t, f (t, s) =
      J t + β * (P (t, hi t) - P (t, lo t)) := by
    intro t ht
    have hsplit : ∀ s, f (t, s) =
        fderiv ℝ P (t, s) (b, 0) + β * fderiv ℝ P (t, s) (0, 1) := by
      intro s
      simp only [hf]
      have : ((b, β) : EuclideanSpace ℝ (Fin d) × ℝ) = (b, 0) + β • ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul]
    have hc1 : Continuous fun s : ℝ => fderiv ℝ P (t, s) (b, 0) :=
      (hDc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hc2 : Continuous fun s : ℝ => fderiv ℝ P (t, s) (0, 1) :=
      (hDc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (f := fun s => fderiv ℝ P (t, s) (b, 0))
      (g := fun s => β * fderiv ℝ P (t, s) (0, 1)) (hc1.intervalIntegrable _ _)
      ((continuous_const.mul hc2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ uIcc (lo t) (hi t),
        HasDerivAt (fun s => P (t, s)) (fderiv ℝ P (t, s) (0, 1)) s := fun s _ =>
      (hPd (t, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc2.intervalIntegrable _ _)]
  have hint1 : IntegrableOn (fun t => fderiv ℝ F t b) B volume :=
    Measure.integrableOn_of_bounded (M := C₁') measure_ball_lt_top.ne
      (measurable_fderiv_apply_const ℝ F b).aestronglyMeasurable
      ((ae_restrict_iff' hBm).mpr (Eventually.of_forall fun t ht => by
        simpa [Real.norm_eq_abs] using hFb t ht))
  have hphi : ContinuousOn (fun t => P (t, hi t)) B :=
    hPc.comp_continuousOn (continuousOn_id.prodMk hhi.continuousOn)
  have hplo : ContinuousOn (fun t => P (t, lo t)) B :=
    hPc.comp_continuousOn (continuousOn_id.prodMk hlo.continuousOn)
  have hdhi' : ContinuousOn (fun t => fderiv ℝ hi t b) B :=
    (hhi.continuousOn_fderiv_of_isOpen hBo le_rfl).clm_apply continuousOn_const
  have hdlo' : ContinuousOn (fun t => fderiv ℝ lo t b) B :=
    (hlo.continuousOn_fderiv_of_isOpen hBo le_rfl).clm_apply continuousOn_const
  have hAB : ∀ t ∈ B, |(β - fderiv ℝ hi t b) * P (t, hi t)| ≤ (|β| + Cm * ‖b‖) * Cm ∧
      |(fderiv ℝ lo t b - β) * P (t, lo t)| ≤ (|β| + Cm * ‖b‖) * Cm := by
    intro t ht
    have p1 := (hbd t ht _ (hM t ht).2).1
    have p2 := (hbd t ht _ (hM t ht).1).1
    constructor
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (hbv t ht b).1)) p1
        (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [(hbv t ht b).2])) p2
        (abs_nonneg _) (by positivity)
  have hA : IntegrableOn (fun t => (β - fderiv ℝ hi t b) * P (t, hi t)) B volume :=
    section5AffineBridge_intOn_of_bdd (c := (|β| + Cm * ‖b‖) * Cm)
      ((continuousOn_const.sub hdhi').mul hphi) fun t ht => (hAB t ht).1
  have hBm' : IntegrableOn (fun t => (fderiv ℝ lo t b - β) * P (t, lo t)) B volume :=
    section5AffineBridge_intOn_of_bdd (c := (|β| + Cm * ‖b‖) * Cm)
      ((hdlo'.sub continuousOn_const).mul hplo) fun t ht => (hAB t ht).2
  rw [h1]
  have hcongr : ∫ t in B, ∫ s in lo t..hi t, f (t, s) = ∫ t in B, (fderiv ℝ F t b +
      ((β - fderiv ℝ hi t b) * P (t, hi t) + (fderiv ℝ lo t b - β) * P (t, lo t))) :=
    setIntegral_congr_fun hBm (fun t ht => by
      rw [hinner t ht, (hFd t ht).2]; ring)
  have hAB' : IntegrableOn (fun t => (β - fderiv ℝ hi t b) * P (t, hi t) +
      (fderiv ℝ lo t b - β) * P (t, lo t)) B volume := hA.add hBm'
  rw [hcongr, integral_add hint1 hAB', hzero, zero_add, integral_add hA hBm']

end Assembly

end PaperFormalization.Internal
