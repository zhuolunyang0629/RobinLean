module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsPlaneTruncationNorm
import PaperFormalization.Internal.Section5LinftyBoundLevelSetHolder
import PaperFormalization.Internal.Section5LinftyBoundLevelSetPlane
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # The source-only quadratic I02 recurrence in dimension two -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The continuous I02 recurrence in dimension two, derived from source data. -/
theorem section5_linfty_i02_plane_level_set_recurrence :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
        (F : E 2 → E 2) (G : E 2 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ (k h : ℝ), 0 ≤ k → k < h →
      let m := volume.restrict (Metric.ball (0 : E 2) 1)
      let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
      let MG := (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal
      let C := (S : ℝ) * (MF * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) * MG)
      m.real {x | h < u.val.fst x} ≤
        (C / (h - k)) ^ (6 : ℝ) * (m.real {x | k < u.val.fst x}) ^ (2 : ℝ) := by
  classical
  exact section5_linfty_i02_plane_truncation_norm.elim fun S hS => by
    refine ⟨S, hS.1, ?_⟩
    intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG k h hk hkh m MF MG C
    have hnorm := hS.2 ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG k hk
    have hlower := section5_linfty_superlevel_truncation_lower m u.val.fst
      (fun x => max (u.val.fst x - k) 0) (Lp.stronglyMeasurable u.val.fst).measurable
      6 (by norm_num) hnorm.1 k h hkh EventuallyEq.rfl
    have hC : 0 ≤ C := mul_nonneg S.coe_nonneg
      (add_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg))
    have hb := section5_linfty_superlevel_rpow_bound_of_power _ _ C (h - k) 6 (1 / 3)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC (sub_pos.mpr hkh) (by norm_num)
      (hlower.trans hnorm.2)
    norm_num only [show (1 / 3 : ℝ) * 6 = 2 by norm_num] at hb
    exact hb

/-- The exact quadratic I02 recurrence on geometric levels in dimension two. -/
theorem section5_linfty_i02_plane_iteration_recurrence :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
        (F : E 2 → E 2) (G : E 2 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ (L : ℝ), 0 < L →
      let m := volume.restrict (Metric.ball (0 : E 2) 1)
      let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
      let MG := (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal
      let C := (S : ℝ) * (MF * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) * MG)
      let y := fun j : ℕ => m.real {x | L * (1 - (1 / 2 : ℝ) ^ j) < u.val.fst x}
      ∀ j, y (j + 1) ≤ (2 * C / L) ^ (6 : ℝ) * (64 : ℝ) ^ j * (y j) ^ (1 + (1 : ℝ)) := by
  classical
  exact section5_linfty_i02_plane_level_set_recurrence.elim fun S hS => by
    refine ⟨S, hS.1, ?_⟩
    intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG L hL m MF MG C y j
    let k := L * (1 - (1 / 2 : ℝ) ^ j)
    let h := L * (1 - (1 / 2 : ℝ) ^ (j + 1))
    have hk : 0 ≤ k := mul_nonneg hL.le (sub_nonneg.mpr
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) : (1 / 2 : ℝ) ^ j ≤ 1))
    have hgap : h - k = L / 2 * (1 / 2 : ℝ) ^ j := by
      dsimp only [h, k]
      rw [pow_succ]
      ring
    have hkh : k < h := sub_pos.mp (by
      rw [hgap]
      exact mul_pos (div_pos hL (by norm_num)) (pow_pos (by norm_num) j))
    have hC : 0 ≤ C := mul_nonneg S.coe_nonneg
      (add_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg))
    have hr := hS.2 ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG k h hk hkh
    have hratio : C / (h - k) = (2 * C / L) * (2 : ℝ) ^ j := by
      rw [hgap, div_pow, one_pow]
      field_simp [hL.ne']
    have hsplit : (C / (h - k)) ^ (6 : ℝ) = (2 * C / L) ^ (6 : ℝ) * (64 : ℝ) ^ j := by
      rw [hratio, Real.mul_rpow (div_nonneg (mul_nonneg (by norm_num) hC) hL.le)
        (pow_nonneg (by norm_num) j), ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) 6 j]
      norm_num
    change y (j + 1) ≤ (C / (h - k)) ^ (6 : ℝ) * (y j) ^ (2 : ℝ) at hr
    rw [hsplit] at hr
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hr

end PaperFormalization.Internal

end
