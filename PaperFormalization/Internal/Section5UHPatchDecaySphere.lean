module

public import PaperFormalization.Internal.Section5UHPatchDecayGeom
public import PaperFormalization.Internal.Section5UHPatchDecayAux
public import PaperFormalization.Internal.Section5SphereBall
public import PaperFormalization.Frozen.Section5SphereProbability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Section 5 (Lemma 5.5): the sphere-decay term on a doubled patch

`section5_pd_sphere_term`: if `v` is continuous on `B(0, R/4)` and its spherical L² deviations from `c₀`
decay like `A (ε + ρ²)^{β/2}` for every `ρ < R/4`, then on a doubled thin legal patch over
`B(ξ, 2r)` (with `‖ξ‖ + 2r < R/4`) the integral of `|v(π x) - c₀|²` is at most
`(K_A A r^β)² · |N₂|`, `K_A = 52²·6^{n-1}·(8 + 36 c₂)/min(1, c₁) + 1` (independent of `β ≤ 1`).
Route: push-forward to the product chart (box bound), `section5_sphere_to_ball` on
`B(0, ‖ξ‖ + 2r)`, ball volume comparison and the lower volume bound of the patch. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Constant arithmetic for the sphere term. -/
theorem section5_pd_const_arith (d : ℕ) {c₁ c₂ A H Y r P q : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr : 0 < r) (hH : H = (8 + 36 * c₂) * r ^ 2)
    (hq : 16 * r ^ 2 = q) (hY0 : 0 ≤ Y) (hY : Y ≤ 52 * A * P) :
    2 * H * Y ^ 2 * 6 ^ d ≤
      ((52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) * A * P) ^ 2 * (min 1 c₁ / 4 * q) := by
  have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
  have hmne : min 1 c₁ ≠ 0 := hm.ne'
  have hZ0 : 0 ≤ 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) := by positivity
  have hKA1 : 1 ≤ 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1 := by
    have : 0 ≤ 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ := by positivity
    linarith
  have hKAm : 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) ≤
      min 1 c₁ * (52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) := by
    have e : min 1 c₁ * (52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) =
        52 ^ 2 * 6 ^ d * (8 + 36 * c₂) + min 1 c₁ := by
      field_simp
    rw [e]
    linarith
  have hKA2 : 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1 ≤
      (52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) ^ 2 := by
    nlinarith
  have hmK : 52 ^ 2 * 6 ^ d * (8 + 36 * c₂) ≤
      min 1 c₁ * (52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) ^ 2 :=
    le_trans hKAm (mul_le_mul_of_nonneg_left hKA2 hm.le)
  have hY2 : Y ^ 2 ≤ (52 * A * P) ^ 2 := pow_le_pow_left₀ hY0 hY 2
  have hH0 : 0 ≤ H := by
    rw [hH]
    positivity
  have hAP : 0 ≤ (A * P) ^ 2 * r ^ 2 := by positivity
  calc 2 * H * Y ^ 2 * 6 ^ d ≤ 2 * H * (52 * A * P) ^ 2 * 6 ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY2 (by positivity)) (by positivity)
    _ = 2 * (52 ^ 2 * 6 ^ d * (8 + 36 * c₂)) * ((A * P) ^ 2 * r ^ 2) := by
        rw [hH]
        ring
    _ ≤ 4 * (min 1 c₁ * (52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) ^ 2) *
          ((A * P) ^ 2 * r ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hAP
        linarith
    _ = ((52 ^ 2 * 6 ^ d * (8 + 36 * c₂) / min 1 c₁ + 1) * A * P) ^ 2 * (min 1 c₁ / 4 * q) := by
        rw [← hq]
        ring

/-- Sphere term: the averaged square of `v ∘ π - c₀` on a doubled thin legal patch. -/
theorem section5_pd_sphere_term {n : ℕ} (hd : 1 ≤ n - 1) {R c₁ c₂ ε A c₀ : ℝ} {β : ℝ≥0}
    (hβ : β ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) (hA : 0 ≤ A)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hvc : ContinuousOn v (Metric.ball 0 (R / 4)))
    (hsph : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => v t - c₀) 2 (Section5.section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (A * (ε + ρ ^ 2) ^ ((β : ℝ) / 2)))
    {ξ : EuclideanSpace ℝ (Fin (n - 1))} (hρm : ‖ξ‖ + 2 * section3Scale ε ξ < R / 4) :
    ∫⁻ x in section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ),
        ‖v (Q (x - a)).fst - c₀‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
        section3Scale ε ξ ^ (β : ℝ)) ^ (2 : ℝ) *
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
  -- sphere decay on `B(0, ‖ξ‖ + 2r)`
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1)))
    (‖ξ‖ + 2 * r)).exists_bound_of_continuousOn hvcm
  have : IsFiniteMeasure (volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (‖ξ‖ + 2 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmemLp : MemLp (fun t => v t - c₀) 2 (volume.restrict (Metric.ball 0 (‖ξ‖ + 2 * r))) :=
    MemLp.of_bound ((hvcm.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) B
      (ae_restrict_of_forall_mem measurableSet_ball fun t ht =>
        hB t (Metric.ball_subset_closedBall ht))
  have hS07 := section5_sphere_to_ball (n - 1) hd (‖ξ‖ + 2 * r) ε A β hρm0 hε hA
    (by positivity) (fun t => v t - c₀) (hvcm.mono Metric.ball_subset_closedBall) hmemLp
    (fun ρ hρ hρρ => hsph ρ hρ (hρρ.trans hρm))
  set Y : ℝ := A * (ε + (‖ξ‖ + 2 * r) ^ 2) ^ ((β : ℝ) / 2) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY : Y ≤ 52 * A * r ^ (β : ℝ) := by
    have h6r : ‖ξ‖ + 2 * r ≤ 6 * r := by linarith
    have h36 : (‖ξ‖ + 2 * r) ^ 2 ≤ 36 * r ^ 2 := by
      calc (‖ξ‖ + 2 * r) ^ 2 ≤ (6 * r) ^ 2 := pow_le_pow_left₀ hρm0.le h6r 2
        _ = 36 * r ^ 2 := by ring
    have hw : ε + (‖ξ‖ + 2 * r) ^ 2 ≤ 52 * r ^ 2 := by linarith
    have h1 := section5_pd_rpow_le hβ (by positivity) (by norm_num) hr0 hw
    calc Y ≤ A * (52 * r ^ (β : ℝ)) := mul_le_mul_of_nonneg_left h1 hA
      _ = 52 * A * r ^ (β : ℝ) := by ring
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
  have hreal := section5_pd_const_arith (n - 1) hc₁ hc₂ hr0 (P := r ^ (β : ℝ))
    (H := (8 + 36 * c₂) * r ^ 2) rfl hr2 hY0 hY
  have hconv : ENNReal.ofReal (2 * ((8 + 36 * c₂) * r ^ 2)) * ENNReal.ofReal Y ^ (2 : ℝ) *
        ENNReal.ofReal (6 ^ (n - 1)) ≤
      ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
        r ^ (β : ℝ)) ^ (2 : ℝ) * ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) := by
    have hH0 : 0 ≤ 2 * ((8 + 36 * c₂) * r ^ 2) := by positivity
    have hKAP : 0 ≤ (52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
        r ^ (β : ℝ) := by
      have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
      positivity
    have hHY : 0 ≤ 2 * ((8 + 36 * c₂) * r ^ 2) * Y ^ 2 := by positivity
    have hKAP2 : 0 ≤ ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
        r ^ (β : ℝ)) ^ 2 := by positivity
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
    _ ≤ (ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
          r ^ (β : ℝ)) ^ (2 : ℝ) * ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2))) *
          ((c : ℝ≥0∞) * volume (Metric.ball ξ r)) := mul_le_mul_left hconv _
    _ = ENNReal.ofReal ((52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1) * A *
          r ^ (β : ℝ)) ^ (2 : ℝ) * ((c : ℝ≥0∞) *
          (ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) * volume (Metric.ball ξ r))) := by ring
    _ ≤ _ := mul_le_mul_right hNle _

end PaperFormalization.Internal
