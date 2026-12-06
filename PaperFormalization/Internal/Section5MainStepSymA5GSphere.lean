module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5UHPatchDecayGeom
public import PaperFormalization.Internal.Section5UHPatchDecayAux
public import PaperFormalization.Internal.Section5UHPatchDecayPush
public import PaperFormalization.Internal.Section5UHPatchDecaySphere
public import PaperFormalization.Internal.Section5MainStepSymA5GBall
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Theorems 1.1 / 1.5, patch estimate with a general profile: the sphere term on a doubled patch for a monotone profile

`section5_pd_sphere_term` (the patch estimate) with the spherical decay `‖v − c₀‖_{S_ρ} ≤ Φ(ρ)` for a profile
`Φ ≥ 0` monotone on `(0, R/4)` in place of `A (ε + ρ²)^{β/2}`: on the doubled patch over
`B(ξ, 2r)` the integral of `|v(π x) − c₀|²` is at most `(K_A Φ(‖ξ‖+2r)/52)² |N₂|`, by
`section5_stepsym_sphere_to_ball_le` on `B(0, ‖ξ‖ + 2r)` (monotonicity of `Φ`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- the profile patch estimate sphere term: the averaged square of `v ∘ π - c₀` on a doubled thin legal patch, for a
monotone profile. -/
theorem section5_stepsym_sphere_term_profile {n : ℕ} (hd : 1 ≤ n - 1) {R c₁ c₂ ε c₀ : ℝ}
    {Φ : ℝ → ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) (hΦ0 : ∀ ρ, 0 ≤ Φ ρ)
    (hΦm : MonotoneOn Φ (Set.Ioo 0 (R / 4)))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hvc : ContinuousOn v (Metric.ball 0 (R / 4)))
    (hsph : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => v t - c₀) 2 (Section5.section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (Φ ρ))
    {ξ : EuclideanSpace ℝ (Fin (n - 1))} (hρm : ‖ξ‖ + 2 * section3Scale ε ξ < R / 4) :
    ∫⁻ x in section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ),
        ‖v (Q (x - a)).fst - c₀‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) *
        Φ (‖ξ‖ + 2 * section3Scale ε ξ) * (1 / 52)) ^ (2 : ℝ) *
        volume (section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ)) := by
  obtain ⟨hr0, hr2, hξr, hεr⟩ := section5_pd_scale hε ξ
  obtain ⟨c, hc⟩ := section5_pd_gap_push a Q
  have hNle : (c : ℝ≥0∞) * (ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) *
      volume (Metric.ball ξ (section3Scale ε ξ))) ≤
      volume (section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ)) := by
    calc _ ≤ (c : ℝ≥0∞) * volume (regionBetween (fun t => -ε / 2 + h 1 t)
          (fun t => ε / 2 + h 0 t) {t | ‖t‖ < R ∧ ‖t - ξ‖ < section3Scale ε ξ}) :=
          mul_le_mul_right (section5_pd_patch_volume_ge hc₁ hε hg (by linarith [norm_nonneg ξ])) _
      _ = volume (section3GapSet Set.univ a Q ε R h ξ (section3Scale ε ξ)) :=
          ((hc ε R h ξ (section3Scale ε ξ)).1).symm
      _ ≤ _ := by
          refine measure_mono ?_
          rintro x ⟨h0, h1, h2, h3, h4⟩
          exact ⟨h0, h1, h2, h3, by linarith⟩
  set r := section3Scale ε ξ with hr
  have hρm0 : 0 < ‖ξ‖ + 2 * r := by positivity
  have hball4 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) (‖ξ‖ + 2 * r) ⊆
      Metric.ball 0 (R / 4) := Metric.closedBall_subset_ball hρm
  have hballsub : Metric.ball ξ (2 * r) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (‖ξ‖ + 2 * r) := by
    intro t ht
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have := norm_le_norm_add_norm_sub' t ξ
    linarith
  have hvcm : ContinuousOn (fun t => v t - c₀) (Metric.closedBall 0 (‖ξ‖ + 2 * r)) :=
    (hvc.mono hball4).sub continuousOn_const
  have hFm : AEMeasurable (fun t => ‖v t - c₀‖ₑ ^ (2 : ℝ))
      (volume.restrict (Metric.ball ξ (2 * r))) :=
    ((hvcm.mono (hballsub.trans Metric.ball_subset_closedBall)).aestronglyMeasurable
      measurableSet_ball).enorm.pow_const _
  have hpush := (hc ε R h ξ (2 * r)).2 (fun t => ‖v t - c₀‖ₑ ^ (2 : ℝ))
    ((8 + 36 * c₂) * r ^ 2) hFm (fun t htR htξ => section5_pd_height_bound hg hc₂ hε t htR htξ)
  -- the ball `L²` norm on `B(0, ‖ξ‖ + 2r)` from the monotone profile
  have hBx := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1)))
    (‖ξ‖ + 2 * r)).exists_bound_of_continuousOn hvcm
  obtain ⟨B, hB⟩ := hBx
  have : IsFiniteMeasure (volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (‖ξ‖ + 2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmemLp : MemLp (fun t => v t - c₀) 2 (volume.restrict (Metric.ball 0 (‖ξ‖ + 2 * r))) :=
    MemLp.of_bound ((hvcm.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) B
      (ae_restrict_of_forall_mem measurableSet_ball fun t ht =>
        hB t (Metric.ball_subset_closedBall ht))
  set Y : ℝ := Φ (‖ξ‖ + 2 * r) with hYdef
  have hY0 : 0 ≤ Y := hΦ0 _
  have hS07 := section5_stepsym_sphere_to_ball_le (n - 1) hd (‖ξ‖ + 2 * r) (ENNReal.ofReal Y)
    ENNReal.ofReal_ne_top (fun t => v t - c₀) (hvcm.mono Metric.ball_subset_closedBall) hmemLp
    (fun ρ hρ hρρ => (hsph ρ hρ (hρρ.trans hρm)).trans (ENNReal.ofReal_le_ofReal
      (hΦm ⟨hρ, hρρ.trans hρm⟩ ⟨hρm0, hρm⟩ hρρ.le)))
  have hY : Y ≤ 52 * Y * (1 / 52) := le_of_eq (by ring)
  have hint_ball : ∫⁻ t in Metric.ball ξ (2 * r), ‖v t - c₀‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal Y ^ (2 : ℝ) * (ENNReal.ofReal (6 ^ (n - 1)) * volume (Metric.ball ξ r)) := by
    calc ∫⁻ t in Metric.ball ξ (2 * r), ‖v t - c₀‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ t in Metric.ball 0 (‖ξ‖ + 2 * r), ‖v t - c₀‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set hballsub
      _ = eLpNorm (fun t => v t - c₀) 2 (volume.restrict (Metric.ball 0 (‖ξ‖ + 2 * r))) ^
            (2 : ℝ) := section5_pd_lintegral_sq_eq hmemLp.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal Y * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1)))
            (‖ξ‖ + 2 * r)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hS07 (by norm_num)
      _ = ENNReal.ofReal Y ^ (2 : ℝ) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (‖ξ‖ + 2 * r)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := mul_le_mul_right (section5_pd_ball_volume_le hr0 (by linarith) ξ) _
  have hreal := section5_pd_const_arith (n - 1) hc₁ hc₂ hr0 (A := Y) (P := 1 / 52)
    (H := (8 + 36 * c₂) * r ^ 2) rfl hr2 hY0 hY
  have hconv : ENNReal.ofReal (2 * ((8 + 36 * c₂) * r ^ 2)) * ENNReal.ofReal Y ^ (2 : ℝ) *
        ENNReal.ofReal (6 ^ (n - 1)) ≤
      ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * Y *
        (1 / 52)) ^ (2 : ℝ) * ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) := by
    have hH0 : 0 ≤ 2 * ((8 + 36 * c₂) * r ^ 2) := by positivity
    have hKAP : 0 ≤ (52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * Y * (1 / 52) := by
      have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
      positivity
    have hHY : 0 ≤ 2 * ((8 + 36 * c₂) * r ^ 2) * Y ^ 2 := by positivity
    have hKAP2 : 0 ≤ ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * Y *
        (1 / 52)) ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hY0 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hKAP (by norm_num), Real.rpow_two, Real.rpow_two,
      ← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul hHY, ← ENNReal.ofReal_mul hKAP2]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ x in section3GapSet Set.univ a Q ε R h ξ (2 * r), ‖v (Q (x - a)).fst - c₀‖ₑ ^ (2 : ℝ)
      ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (2 * ((8 + 36 * c₂) * r ^ 2)) *
          ∫⁻ t in Metric.ball ξ (2 * r), ‖v t - c₀‖ₑ ^ (2 : ℝ)) := hpush
    _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (2 * ((8 + 36 * c₂) * r ^ 2)) *
          (ENNReal.ofReal Y ^ (2 : ℝ) *
            (ENNReal.ofReal (6 ^ (n - 1)) * volume (Metric.ball ξ r)))) :=
        mul_le_mul_right (mul_le_mul_right hint_ball _) _
    _ = (ENNReal.ofReal (2 * ((8 + 36 * c₂) * r ^ 2)) * ENNReal.ofReal Y ^ (2 : ℝ) *
          ENNReal.ofReal (6 ^ (n - 1))) * ((c : ℝ≥0∞) * volume (Metric.ball ξ r)) := by ring
    _ ≤ (ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * Y *
          (1 / 52)) ^ (2 : ℝ) * ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2))) *
          ((c : ℝ≥0∞) * volume (Metric.ball ξ r)) := mul_le_mul_left hconv _
    _ = ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * Y *
          (1 / 52)) ^ (2 : ℝ) * ((c : ℝ≥0∞) *
          (ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) * volume (Metric.ball ξ r))) := by ring
    _ ≤ _ := mul_le_mul_right hNle _

end PaperFormalization.Internal

end
