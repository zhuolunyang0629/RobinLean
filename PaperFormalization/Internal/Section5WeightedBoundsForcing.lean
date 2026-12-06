module

public import PaperFormalization.Internal.Section5WeightedBoundsAE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Power-forcing estimate for the Section 5 weighted norm -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

/-- A power bound for a scalar forcing controls its weighted norm on a ball. -/
theorem section5_power_forcing_weight
    (d : ℕ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (β σ s K : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hσ : σ ≤ 2 * s + β)
    (hG : AEStronglyMeasurable G
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0})))
    (hbound : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ K * ‖t‖ ^ (1 + β)) :
    PaperFormalization.Section5.section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G ≤
      ENNReal.ofReal (K * R ^ (β - σ + 2 * s)) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R \ {0}
  let α : ℝ := β - σ + 2 * s
  let C : ℝ := K * R ^ α
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hK (Real.rpow_nonneg hR.le _)
  have hsub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro t ht
    exact ht.1
  have hsource : ∀ᵐ t ∂volume.restrict U, |G t| ≤ K * ‖t‖ ^ (1 + β) :=
    ae_restrict_of_ae_restrict_of_subset hsub hbound
  have hU : MeasurableSet U :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))
  have hweighted : ∀ᵐ t ∂volume.restrict U,
      |G t| ≤ C * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s)) := by
    filter_upwards [hsource, ae_restrict_mem hU] with t hGt ht
    have htnz : t ≠ 0 := by simpa [U] using ht.2
    have hr : 0 < ‖t‖ := norm_pos_iff.mpr htnz
    have hrR : ‖t‖ < R := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp ht.1)
    have hrpowtwo : ‖t‖ ^ (2 : ℝ) = ‖t‖ ^ (2 : ℕ) := by
      calc
        ‖t‖ ^ (2 : ℝ) = ‖t‖ ^ ((2 : ℕ) : ℝ) := by norm_num
        _ = ‖t‖ ^ (2 : ℕ) := Real.rpow_natCast _ _
    have hqR : ‖t‖ ^ (2 : ℝ) ≤ ε + ‖t‖ ^ (2 : ℝ) := by
      have hnonneg : 0 ≤ ‖t‖ ^ (2 : ℝ) := Real.rpow_nonneg (norm_nonneg t) 2
      linarith [hε]
    have hpowq : ‖t‖ ^ (2 * (1 - s)) ≤
        (ε + ‖t‖ ^ 2) ^ (1 - s) := by
      rw [Real.rpow_mul (norm_nonneg t) 2 (1 - s)]
      calc
        _ ≤ (ε + ‖t‖ ^ (2 : ℝ)) ^ (1 - s) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg t) 2) hqR
            (by linarith [hs'])
        _ = (ε + ‖t‖ ^ 2) ^ (1 - s) := by rw [← hrpowtwo]
    have hpowR : ‖t‖ ^ α ≤ R ^ α :=
      Real.rpow_le_rpow hr.le hrR.le hα
    have hexp : 1 + β = α + ((σ - 1) + 2 * (1 - s)) := by
      dsimp [α]
      ring
    have hidentity : ‖t‖ ^ (1 + β) =
        ‖t‖ ^ α * (‖t‖ ^ (σ - 1) * ‖t‖ ^ (2 * (1 - s))) := by
      calc
        ‖t‖ ^ (1 + β) = ‖t‖ ^ (α + ((σ - 1) + 2 * (1 - s))) := by rw [hexp]
        _ = ‖t‖ ^ α * ‖t‖ ^ ((σ - 1) + 2 * (1 - s)) :=
          Real.rpow_add hr α ((σ - 1) + 2 * (1 - s))
        _ = ‖t‖ ^ α * (‖t‖ ^ (σ - 1) * ‖t‖ ^ (2 * (1 - s))) := by
          rw [Real.rpow_add hr (σ - 1) (2 * (1 - s))]
    have hradial : ‖t‖ ^ α * (‖t‖ ^ (σ - 1) * ‖t‖ ^ (2 * (1 - s))) ≤
        R ^ α * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s)) := by
      calc
        _ ≤ R ^ α * (‖t‖ ^ (σ - 1) * ‖t‖ ^ (2 * (1 - s))) :=
          mul_le_mul_of_nonneg_right hpowR (by positivity)
        _ ≤ R ^ α * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hpowq (by positivity)
          · positivity
    calc
      |G t| ≤ K * ‖t‖ ^ (1 + β) := hGt
      _ = K * (‖t‖ ^ α * (‖t‖ ^ (σ - 1) * ‖t‖ ^ (2 * (1 - s)))) := by rw [hidentity]
      _ ≤ K * (R ^ α * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s))) :=
        mul_le_mul_of_nonneg_left hradial hK
      _ = C * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s)) := by
        dsimp [C]
        ring
  have hG' : AEStronglyMeasurable G (volume.restrict U) := by
    simpa [U] using hG
  have hnorm :=
    (PaperFormalization.Internal.section5_weighted_ae_bound d ε hε (σ - 1) s C
      (Metric.ball 0 R) ℝ G hC hG').2 hweighted
  simpa [C, α] using hnorm

end PaperFormalization.Internal
