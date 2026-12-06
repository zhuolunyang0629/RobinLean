module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneIterationBound
import PaperFormalization.Internal.Section5H10Linear
import PaperFormalization.Internal.Section5ReducedLinear
import Mathlib.Tactic.Linarith

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d = 1`: the uniform bound -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Lemma 5.3, regime `0 < ε ≤ 1` in dimension d = 1: the `L^∞` bound with one constant
chosen before ε, γ and s, and no hypotheses beyond the source data. -/
theorem section5_linfty_i01_exists_weighted_norm_bound_one
    (d : ℕ) (hd : d = 1) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
          section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by
  classical
  exact (section5_linfty_i01_exists_positive_norm_bound_one d hd σ hσ).elim fun C hC => by
    refine ⟨C, hC.1, ?_⟩
    intro ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let B : O d := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let T := C * ((section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
      (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal)
    have hupper : ∀ᵐ x ∂m, u.val.fst x ≤ T :=
      hC.2 ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG
    have hneg0 : section5_mem_h10 B (-u) := by
      simpa only [neg_one_smul, zero_smul, add_zero] using
        section5_h10_linear d B u u (-1) 0 hu0 hu0
    have hneg : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ
        (-u) (fun x => -F x) (fun x => -G x) := by
      simpa only [neg_one_smul, zero_smul, add_zero, neg_one_mul, zero_mul] using
        section5_reduced_linear d B ε 1 γ hε zero_lt_one hγ u u F F G G (-1) 0 hu hu
    have hFn : section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => -F x) =
        section5WeightedNorm ε hε σ s (Metric.ball 0 1) F := by
      simp only [section5WeightedNorm, norm_neg]
    have hGn : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) (fun x => -G x) =
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G := by
      simp only [section5WeightedNorm, norm_neg]
    have hlower : ∀ᵐ x ∂m, (-u).val.fst x ≤ T := by
      have hh := hC.2 ε γ s hε hγ hε1 hs hs1 (-u) (fun x => -F x) (fun x => -G x)
        hneg0 hneg (by rw [hFn]; exact hF) (by rw [hGn]; exact hG)
      rw [hFn, hGn] at hh
      exact hh
    have hnegRep : ((-u).val.fst : E d → ℝ) =ᵐ[m] fun x => -u.val.fst x := Lp.coeFn_neg u.val.fst
    have hbound : ∀ᵐ x ∂m, ‖u.val.fst x‖ ≤ T := by
      filter_upwards [hupper, hlower, hnegRep] with x hx hy hz
      rw [hz] at hy
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hy], hx⟩
    have hnorm : eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal T := by
      simpa only [m, TopologicalSpace.Opens.coe_mk, ENNReal.toReal_top, inv_zero,
        ENNReal.rpow_zero, one_mul] using
        eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (Lp.aestronglyMeasurable u.val.fst) hbound
    simpa only [m, T, ENNReal.ofReal_mul hC.1.le,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hF.ne, ENNReal.ofReal_toReal hG.ne] using hnorm

end PaperFormalization.Internal

end
