module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsIterationBound
import PaperFormalization.Internal.Section5H10Linear
import PaperFormalization.Internal.Section5ReducedLinear
import Mathlib.Tactic.Linarith

/-! # Lemma 5.3 for `ε ≥ 1`: the essential supremum from both signs of the equation -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Both signs of the equation give the large-ε essential-supremum estimate in terms
of normalized forcing norms, with a dimension-only constant selected first. -/
theorem section5_linfty_i02_exists_normalized_norm_bound
    (d : ℕ) (hd : 3 ≤ d) :
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
    ∃ D : ℝ, 0 < D ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal (D * ((S : ℝ) *
        ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal + (S : ℝ) *
          (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal))) := by
  classical
  intro m S
  exact (section5_linfty_i02_exists_positive_norm_bound d hd).elim fun D hD => by
    refine ⟨D, hD.1, ?_⟩
    intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
    let B : O d := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let T : ℝ := D * ((S : ℝ) *
      ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal + (S : ℝ) *
        (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal))
    have hupper : ∀ᵐ x ∂m, u.val.fst x ≤ T :=
      hD.2 ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
    have hneg0 : section5_mem_h10 B (-u) := by
      simpa only [neg_one_smul, zero_smul, add_zero] using
        section5_h10_linear d B u u (-1) 0 hu0 hu0
    have hneg : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ
        (-u) (fun x => -F x) (fun x => -G x) := by
      simpa only [neg_one_smul, zero_smul, add_zero, neg_one_mul, zero_mul] using
        section5_reduced_linear d B ε 1 γ hε zero_lt_one hγ u u F F G G (-1) 0 hu hu
    have hFn : section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => -F x) < ⊤ := by
      simpa only [section5WeightedNorm, norm_neg] using hF
    have hGn : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) (fun x => -G x) < ⊤ := by
      simpa only [section5WeightedNorm, norm_neg] using hG
    have hFN : eLpNorm (fun x => ε⁻¹ • (-F x)) ∞ m = eLpNorm (fun x => ε⁻¹ • F x) ∞ m := by
      rw [show (fun x => ε⁻¹ • (-F x)) = -(fun x => ε⁻¹ • F x) from by
        funext x; simp only [Pi.neg_apply, smul_neg]]
      exact eLpNorm_neg _ _ _
    have hGN : eLpNorm (fun x => ε⁻¹ * (-G x)) (d : ℝ≥0∞) m =
        eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m := by
      rw [show (fun x => ε⁻¹ * (-G x)) = -(fun x => ε⁻¹ * G x) from by
        funext x; simp only [Pi.neg_apply, mul_neg]]
      exact eLpNorm_neg _ _ _
    have hlower : ∀ᵐ x ∂m, (-u).val.fst x ≤ T := by
      have hn := hD.2 ε γ σ s hε hγ hε1 hσ hs (-u) (fun x => -F x) (fun x => -G x) hneg0 hneg hFn hGn
      change ∀ᵐ x ∂m, (-u).val.fst x ≤ D * ((S : ℝ) *
        ((eLpNorm (fun x => ε⁻¹ • (-F x)) ∞ m).toReal + (S : ℝ) *
          (eLpNorm (fun x => ε⁻¹ * (-G x)) (d : ℝ≥0∞) m).toReal)) at hn
      rw [hFN, hGN] at hn
      exact hn
    have hnegRep : ((-u).val.fst : E d → ℝ) =ᵐ[m] fun x => -u.val.fst x :=
      Lp.coeFn_neg u.val.fst
    have hbound : ∀ᵐ x ∂m, ‖u.val.fst x‖ ≤ T := by
      filter_upwards [hupper, hlower, hnegRep] with x hx hy hz
      rw [hz] at hy
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hy], hx⟩
    simpa only [m, T, TopologicalSpace.Opens.coe_mk, ENNReal.toReal_top, inv_zero,
      ENNReal.rpow_zero, one_mul] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (Lp.aestronglyMeasurable u.val.fst) hbound

end PaperFormalization.Internal

end
