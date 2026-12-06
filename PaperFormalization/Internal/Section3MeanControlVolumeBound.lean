module

public import PaperFormalization.Internal.Section3MeanControlSliceBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: bound of the tangential test term

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Bound for the tangential test term of the frozen identity. -/
theorem section3MC_volume_bound {n : ℕ} {ε R c₁ c₂ r κ₂ M₁ M₂ S m : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) {ξ : E (n - 1)}
    (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      0 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.closedBall ξ (r / 2))
    (hM₁ : ∀ t w, |fderiv ℝ φ t w| ≤ M₁ / r * ‖w‖)
    (hM₂ : ∀ t w, |fderiv ℝ (fun t => fderiv ℝ φ t w) t w| ≤ M₂ / r ^ 2 * ‖w‖ ^ 2)
    (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (hκ₂ : 0 ≤ κ₂)
    {N₂ : Set (E n)} (hN₂o : IsOpen N₂) {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v N₂)
    (hXN : ∀ z ∈ Ioo (-ε) ε, ∀ t ∈ Metric.ball ξ (2 * r), a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) ∈ N₂)
    (hS : ∀ x ∈ N₂, |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ S) :
    let Xc : ℝ → E (n - 1) → E n := fun z t =>
      a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))
    let F : E (n - 1) × ℝ → ℝ := fun p =>
      (ε + h 0 p.1 - h 1 p.1) / (2 * ε) * ∑ j, fderiv ℝ φ p.1 (EuclideanSpace.single j 1) *
        (fderiv ℝ (fun t => v (Xc p.2 t)) p.1 (EuclideanSpace.single j 1) -
          (fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1) +
            (fderiv ℝ (h 0) p.1 (EuclideanSpace.single j 1) -
              fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1)) * ((p.2 + ε) / (2 * ε))) *
            fderiv ℝ v (Xc p.2 p.1) (Q.symm (WithLp.toLp 2 (0, 1))))
    Integrable F ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε))) →
    ENNReal.ofReal |∫ p, F p ∂((volume.restrict (Metric.ball 0 R)).prod
        (volume.restrict (Ioo (-ε) ε)))| ≤
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε)) *
        ∫⁻ p, ENNReal.ofReal |v (Xc p.2 p.1) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
          (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * S *
        (volume (Metric.ball ξ r)).toReal) := by
  intro Xc F hFi
  have hC1 := section3C1_graph_contDiffOn h hgeom
  set B := Metric.ball ξ r with hB
  set I := Ioo (-ε) ε with hI
  have hBU : B ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hS0 : 0 ≤ S := by
    obtain ⟨t, ht⟩ : (Metric.ball ξ (2 * r)).Nonempty := ⟨ξ, Metric.mem_ball_self (by linarith)⟩
    exact (abs_nonneg _).trans (hS _ (hXN 0 ⟨by linarith, hε⟩ t ht))
  set P : ℝ := κ₂ * r ^ 2 / (2 * ε) with hP
  set P' : ℝ := 2 * c₂ * (5 * r) / (2 * ε) with hP'
  set K : ℝ := 3 * c₂ * (5 * r) * S with hK
  set α : ℝ := ((n - 1 : ℕ) : ℝ) * (M₂ / r ^ 2 * P + M₁ / r * P') with hα
  set β : ℝ := ((n - 1 : ℕ) : ℝ) * (M₁ / r * P * K) * (volume B).toReal with hβ
  have hαeq : α = ((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) := by
    rw [hα, hP, hP']
    field_simp
    try ring
  have hβeq : β * (2 * ε) = ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * S *
      (volume B).toReal := by
    rw [hβ, hP, hK]
    field_simp
    try ring
  have hslice (z : ℝ) (hz : z ∈ I) :
      |∫ t, F (t, z) ∂(volume.restrict (Metric.ball 0 R))| ≤
        α * (∫ t in B, |v (Xc z t) - m|) + β :=
    section3MC_volume_slice (m := m) hε hr hc₂ h hgeom a Q hball hnorm hthick hφ hφc hφs hM₁ hM₂
      hN₂o hv hXN hS hz
  -- integrate over the vertical variable
  have hcontV : ContinuousOn (fun p : E (n - 1) × ℝ => v (Xc p.2 p.1)) (B ×ˢ I) := by
    have hXcont : ContinuousOn (fun p : E (n - 1) × ℝ => Xc p.2 p.1) (B ×ˢ I) := by
      have hC0 := hC1.1.continuousOn.mono (hBU.trans hball)
      have hC1' := hC1.2.continuousOn.mono (hBU.trans hball)
      simp only [Xc]
      refine continuousOn_const.add (Q.symm.continuous.comp_continuousOn
        ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn ?_))
      refine continuousOn_fst.prodMk ?_
      refine (continuousOn_const.add (hC1'.comp continuousOn_fst
        (fun p (hp : p ∈ B ×ˢ I) => hp.1))).add ?_
      refine (((continuousOn_const.add (hC0.comp continuousOn_fst
        (fun p (hp : p ∈ B ×ˢ I) => hp.1))).sub
        (hC1'.comp continuousOn_fst (fun p (hp : p ∈ B ×ˢ I) => hp.1))).mul
          (continuousOn_snd.add continuousOn_const)).div_const _
    exact hv.continuousOn.comp hXcont (fun p hp => hXN p.2 hp.2 p.1 (hBU hp.1))
  have hmeasB : (volume.restrict B).prod (volume.restrict I) =
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict (B ×ˢ I) :=
    Measure.prod_restrict _ _
  have hAEM : AEMeasurable (fun p : E (n - 1) × ℝ => ENNReal.ofReal |v (Xc p.2 p.1) - m|)
      ((volume.restrict B).prod (volume.restrict I)) := by
    rw [hmeasB]
    exact (((hcontV.sub continuousOn_const).abs).aemeasurable
      (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)).ennreal_ofReal
  rw [integral_prod_symm F hFi]
  calc ENNReal.ofReal |∫ z, ∫ t, F (t, z) ∂(volume.restrict (Metric.ball 0 R))
        ∂(volume.restrict I)|
      ≤ ∫⁻ z, ENNReal.ofReal |∫ t, F (t, z) ∂(volume.restrict (Metric.ball 0 R))|
          ∂(volume.restrict I) := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ z, (ENNReal.ofReal α * (∫⁻ t in B, ENNReal.ofReal |v (Xc z t) - m|) +
          ENNReal.ofReal β) ∂(volume.restrict I) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have hint : IntegrableOn (fun t => |v (Xc z t) - m|) B := by
          refine section3MC_integrableOn_ball ?_ hr
          have hVc : ContinuousOn (fun t => v (Xc z t)) (Metric.ball ξ (2 * r)) :=
            hv.continuousOn.comp ((section3MC_fibre_contDiffOn z h hgeom a Q).continuousOn.mono
              hball) (fun t ht => hXN z hz t ht)
          exact (hVc.sub continuousOn_const).abs
        have hα0 : 0 ≤ α := by
          rw [hαeq]
          apply div_nonneg _ (by linarith)
          exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hM₂0 hκ₂)
            (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hM₁0))
        calc ENNReal.ofReal |∫ t, F (t, z) ∂(volume.restrict (Metric.ball 0 R))|
            ≤ ENNReal.ofReal (α * (∫ t in B, |v (Xc z t) - m|) + β) :=
              ENNReal.ofReal_le_ofReal (hslice z hz)
          _ ≤ ENNReal.ofReal α * ENNReal.ofReal (∫ t in B, |v (Xc z t) - m|) +
                ENNReal.ofReal β := by
              rw [← ENNReal.ofReal_mul hα0]
              exact ENNReal.ofReal_add_le
          _ = _ := by
              rw [ofReal_integral_eq_lintegral_ofReal hint
                (Filter.Eventually.of_forall fun t => abs_nonneg _)]
    _ = ENNReal.ofReal α * (∫⁻ z, (∫⁻ t in B, ENNReal.ofReal |v (Xc z t) - m|)
          ∂(volume.restrict I)) + ENNReal.ofReal β * ENNReal.ofReal (2 * ε) := by
        rw [lintegral_add_right' _ aemeasurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, Measure.restrict_apply_univ, hI, Real.volume_Ioo,
          show ε - -ε = 2 * ε by ring]
    _ = _ := by
        have hP0 : 0 ≤ P := div_nonneg (mul_nonneg hκ₂ (sq_nonneg r)) (by linarith)
        have hK0 : 0 ≤ K := mul_nonneg (by positivity) hS0
        have hβ0 : 0 ≤ β := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (div_nonneg hM₁0 hr.le) hP0) hK0)) ENNReal.toReal_nonneg
        rw [lintegral_prod_symm _ hAEM, ← ENNReal.ofReal_mul hβ0, hβeq, hαeq]

end PaperFormalization.Internal
