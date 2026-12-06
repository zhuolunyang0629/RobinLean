module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperFormalization.Internal.H1ConvolutionLeft
public import PaperFormalization.Internal.H1InteriorCutoff
public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.Section5RadialTraceRay
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # Interior mollification of a continuous H1 function with controlled radial gradient energy (A02). -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Metric PaperFormalization.Sobolev
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace PaperFormalization.Internal

theorem section5_radial_jensen_smul {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρm : Measurable ρ) (hρ1 : ∫ y, ρ y = 1)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hG : AEMeasurable (fun y => ‖G y‖ₑ) volume) :
    ‖∫ y, ρ y • G y‖ₑ ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * ‖G y‖ₑ ^ 2 := by
  have hint : Integrable ρ := by
    by_contra h
    rw [integral_undef h] at hρ1
    exact zero_ne_one hρ1
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (fun y => ENNReal.ofReal (ρ y)) with hμ
  have hρe : Measurable fun y => ENNReal.ofReal (ρ y) := hρm.ennreal_ofReal
  have hμ1 : μ univ = 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hρ0), hρ1]
    simp
  have hacG : AEMeasurable (fun y => ‖G y‖ₑ) μ :=
    hG.mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 : ∫⁻ y, ‖G y‖ₑ ∂μ = ∫⁻ y, ENNReal.ofReal (ρ y) * ‖G y‖ₑ := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hρe.aemeasurable hG]
    rfl
  have h3 : ∫⁻ y, ‖G y‖ₑ ^ 2 ∂μ = ∫⁻ y, ENNReal.ofReal (ρ y) * ‖G y‖ₑ ^ 2 := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hρe.aemeasurable
      (hG.pow_const 2)]
    rfl
  have h1 : ‖∫ y, ρ y • G y‖ₑ ≤ ∫⁻ y, ‖G y‖ₑ ∂μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    rw [h2]
    refine lintegral_congr fun y => ?_
    rw [enorm_smul, Real.enorm_eq_ofReal (hρ0 y)]
  calc ‖∫ y, ρ y • G y‖ₑ ^ 2 ≤ (∫⁻ y, ‖G y‖ₑ ∂μ) ^ 2 := by gcongr
    _ ≤ μ univ * ∫⁻ y, ‖G y‖ₑ ^ 2 ∂μ := section5_radial_lintegral_sq_le μ _ hacG
    _ = _ := by rw [hμ1, one_mul, h3]

theorem section5_radial_mollify {d : ℕ} {R s : ℝ} (hs : s < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgm : Measurable g)
    (hv : ContinuousOn v (ball 0 R))
    (hvg : has_weak_gradient_on ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ v g) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) s,
        Tendsto (fun n => F n x) atTop (𝓝 (v x))) ∧
      ∀ n, ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, ‖gradient (F n) x‖ₑ ^ 2 ≤
        ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 := by
  set t : ℝ := (s + R) / 2 with ht
  have hst : s < t := by rw [ht]; linarith
  have htR : t < R := by rw [ht]; linarith
  obtain ⟨χ, hχ, hcχ, hsχ, hχ1, -, hχg⟩ := exists_contDiff_compact_cutoff_of_isCompact
    (U := ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) t)
    (fun x hx => mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) htR))
  have hχK : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t, χ x = 1 :=
    fun x hx => Filter.Eventually.self_of_nhdsSet hχ1 x hx
  have hvt : Continuous (fun x => χ x * v x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
    · exact (hχ.continuous.continuousOn.mul hv).continuousAt (isOpen_ball.mem_nhds hx)
    · have hx' : x ∉ tsupport χ := fun h => hx (hsχ h)
      have h0 : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx'
      have : (fun x => χ x * v x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h0] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr this.symm
  have hvg' := has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hvg hχ hcχ hsχ
  have hδ : 0 < t - s := by linarith
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨(t - s) / (2 * ((n : ℝ) + 2)), (t - s) / ((n : ℝ) + 2),
      div_pos hδ (by positivity), div_lt_div_of_pos_left hδ (by positivity) (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hφle : ∀ n, (φ n).rOut ≤ t - s := fun n =>
    div_le_self hδ.le (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  refine ⟨fun n x => ∫ y, (φ n).normed volume y * (χ (x - y) * v (x - y)), fun n => ?_, ?_, ?_⟩
  · exact (contDiff_and_hasGradientAt_convolution_left hvg' (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed).1
  · intro x hx
    have hxt : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t :=
      closedBall_subset_closedBall hst.le hx
    have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hvt x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    rwa [hχK x hxt, one_mul] at h
  · intro n
    set ρ := (φ n).normed (volume : Measure (EuclideanSpace ℝ (Fin d))) with hρ
    have hρ0 : ∀ y, 0 ≤ ρ y := (φ n).nonneg_normed
    have hρm : Measurable ρ := (φ n).continuous_normed.measurable
    have hρ1 : ∫ y, ρ y = 1 := (φ n).integral_normed
    have hρe : Measurable fun y => ENNReal.ofReal (ρ y) := hρm.ennreal_ofReal
    have hone : ∫⁻ y, ENNReal.ofReal (ρ y) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (φ n).integrable_normed
        (Eventually.of_forall hρ0), hρ1]
      simp
    have hgrad := (contDiff_and_hasGradientAt_convolution_left hvg'
      ((φ n).contDiff_normed (μ := volume))
      ((φ n).hasCompactSupport_normed (μ := volume))).2
    set ĝ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => χ x • g x + v x • gradient χ x with hĝ
    let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z => ‖g z‖ₑ ^ 2)
    have hhm : Measurable h := (hgm.enorm.pow_const 2).indicator isOpen_ball.measurableSet
    have hĝm : AEStronglyMeasurable ĝ volume :=
      (locallyIntegrableOn_univ.mp hvg'.2.1).aestronglyMeasurable
    have hpt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) s,
        ‖gradient (fun x => ∫ y, ρ y * (χ (x - y) * v (x - y))) x‖ₑ ^ 2 ≤
          ∫⁻ y, ENNReal.ofReal (ρ y) * h (x - y) := by
      intro x hx
      rw [(hgrad x).gradient]
      refine (section5_radial_jensen_smul ρ hρ0 hρm hρ1 (fun y => ĝ (x - y)) ?_).trans
        (lintegral_mono fun y => ?_)
      · exact (hĝm.comp_quasiMeasurePreserving
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left
            x).quasiMeasurePreserving).enorm
      · by_cases hy : ρ y = 0
        · simp [hy]
        · have hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (φ n).rOut := by
            rw [← (φ n).support_normed_eq (μ := volume)]
            exact hy
          have hxy : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
            rw [mem_closedBall_zero_iff]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ s + (t - s) := add_le_add (mem_closedBall_zero_iff.mp hx)
                  ((mem_ball_zero_iff.mp hyb).le.trans (hφle n))
              _ = t := by ring
          have hxyR : x - y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R :=
            mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hxy) htR)
          have h1 : h (x - y) = ‖g (x - y)‖ₑ ^ 2 := indicator_of_mem hxyR _
          have h2 : ĝ (x - y) = g (x - y) := by
            simp [hĝ, hχK _ hxy, hχg _ hxy]
          rw [h1, h2]
    calc ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s,
          ‖gradient (fun x => ∫ y, ρ y * (χ (x - y) * v (x - y))) x‖ₑ ^ 2
        ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s,
          ∫⁻ y, ENNReal.ofReal (ρ y) * h (x - y) :=
          setLIntegral_mono' measurableSet_closedBall hpt
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ y) * h (x - y) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ρ y) * h (x - y) :=
          lintegral_lintegral_swap
            ((hρe.comp measurable_snd).mul (hhm.comp (measurable_fst.sub measurable_snd))).aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ x, h x := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self h y]
      _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * ∫⁻ x, h x := lintegral_mul_const _ hρe
      _ = _ := by rw [hone, one_mul, lintegral_indicator isOpen_ball.measurableSet]

end PaperFormalization.Internal
