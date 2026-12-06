module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsTwoLeTruncationNorm
public import PaperFormalization.Internal.Section5LinftyBoundLevelSetPlane
import Mathlib.Tactic.Positivity

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d ≥ 2`: the level-set recurrence -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

theorem section5_linfty_i01_exists_level_set_recurrence_two_le
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p C : ℝ, (d : ℝ) + 2 < p ∧ 0 < C ∧
      ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ), ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ k h : ℝ, 0 ≤ k → k < h →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      let q : ℝ := 2 + 4 / (d : ℝ)
      let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
        (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
      ν.real {x | h < u.val.fst x} ≤
        (C * M / (h - k)) ^ q * (ν.real {x | k < u.val.fst x}) ^ ((1 / 2 - 1 / p) * q) := by
  exact (section5_linfty_i01_exists_truncation_norm_bound_two_le d hd σ hσ).elim fun p hp =>
    hp.elim fun C hC => by
      refine ⟨p, C, hC.1, hC.2.1, ?_⟩
      intro ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG k h hk hkh ν q M
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hq0 : 0 < q := by dsimp only [q]; positivity
      let Q : ℝ≥0 := ⟨q, hq0.le⟩
      have hQ : ENNReal.ofReal q = (Q : ℝ≥0∞) := by
        change ENNReal.ofReal (Q : ℝ) = (Q : ℝ≥0∞)
        exact ENNReal.ofReal_coe_nnreal
      have hn := hC.2.2 ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG k hk
      change MemLp _ (ENNReal.ofReal q) ν ∧ (eLpNorm _ (ENNReal.ofReal q) ν).toReal ≤
        C * M * (ν.real {x | k < u.val.fst x}) ^ (1 / 2 - 1 / p) at hn
      rw [hQ] at hn
      have hlower := section5_linfty_superlevel_truncation_lower ν u.val.fst
        (fun x => max (u.val.fst x - k) 0) (Lp.stronglyMeasurable u.val.fst).measurable
        Q (by exact_mod_cast hq0) hn.1 k h hkh EventuallyEq.rfl
      exact section5_linfty_superlevel_rpow_bound_of_power _ _ (C * M) (h - k) q
        (1 / 2 - 1 / p) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hC.2.1.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (sub_pos.mpr hkh) hq0 (hlower.trans hn.2)

end PaperFormalization.Internal

end
