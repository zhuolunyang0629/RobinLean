module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsData
public import PaperFormalization.Internal.Section5LinftyBoundEnergy
public import PaperFormalization.Internal.Section5LinftyBoundTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lemma 5.3 for `0 < ε ≤ 1`: weighted energy on the actual `H¹₀` truncation -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The small-ε weighted energy inequality for an actual shifted H¹₀ truncation, derived
from the source data and the proved energy identity. -/
theorem section5_linfty_i01_truncation_energy
    (d : ℕ) (hd : 2 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ v : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v ∧
      (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => max (u.val.fst x - k) 0) ∧
      (v.val.snd : E d → E d) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => if k < u.val.fst x then u.val.snd x else 0) ∧
      (∫ x, (ε + ‖x‖ ^ 2) * ‖v.val.snd x‖ ^ 2
        ∂volume.restrict (Metric.ball 0 1)) ≤
        (∫ x, inner ℝ (F x) (v.val.snd x) ∂volume.restrict (Metric.ball 0 1)) -
        (∫ x, (G x) * v.val.fst x ∂volume.restrict (Metric.ball 0 1)) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  have hdata := section5_linfty_i01_data_memLp_two d hd ε γ σ s
    hε hε1 hγ hσ hs hs1 u F G hu hF hG
  exact (section5_linfty_h10_truncation d ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    u hu0 k hk).elim fun v hv => by
    have hi := section5_linfty_h10_energy_identity d 1 ε γ hε hγ
      u F G hdata.1 hdata.2 hu v hv.1
    have hpair : (∫ x, inner ℝ ((ε + ‖x‖ ^ 2) • u.val.snd x) (v.val.snd x) ∂m) =
        ∫ x, inner ℝ ((ε + ‖x‖ ^ 2) • v.val.snd x) (v.val.snd x) ∂m := by
      apply integral_congr_ae
      filter_upwards [hv.2.2] with x hx
      rw [hx]
      by_cases h : k < u.val.fst x
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, inner_zero_right]
    have hm : 0 ≤ (2 * γ⁻¹) * ∫ x, u.val.fst x * v.val.fst x ∂m := by
      apply mul_nonneg (by positivity)
      apply integral_nonneg_of_ae
      filter_upwards [hv.2.1] with x hx
      change 0 ≤ u.val.fst x * v.val.fst x
      rw [hx]
      by_cases h : k < u.val.fst x
      · exact mul_nonneg (hk.trans h.le) (le_max_right _ _)
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
    refine ⟨v, hv.1, hv.2.1, hv.2.2, ?_⟩
    rw [hpair] at hi
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
    linarith only [hi, hm]

end PaperFormalization.Internal

end
