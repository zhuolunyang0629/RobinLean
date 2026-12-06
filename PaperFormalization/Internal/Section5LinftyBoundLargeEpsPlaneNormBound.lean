module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsPlaneIterationBound
import PaperFormalization.Internal.Section5H10Linear
import PaperFormalization.Internal.Section5ReducedLinear
import Mathlib.Tactic.Linarith

/-! # The plane I02 essential supremum from both signs of the equation -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section5_linfty_plane_neg_h10
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u) :
    section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (-u) := by
  simpa only [neg_one_smul, zero_smul, add_zero] using
    section5_h10_linear 2 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u u (-1) 0 hu0 hu0

private theorem section5_linfty_plane_neg_reduced
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
    (F : E 2 → E 2) (G : E 2 → ℝ)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G) :
    section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ (-u) (fun x => -F x) (fun x => -G x) := by
  simpa only [neg_one_smul, zero_smul, add_zero, neg_one_mul, zero_mul] using
    section5_reduced_linear 2 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ ε 1 γ
      hε zero_lt_one hγ u u F F G G (-1) 0 hu hu

private theorem section5_linfty_plane_norm_le_of_both
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
    (T : ℝ)
    (hu : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), u.val.fst x ≤ T)
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), (-u).val.fst x ≤ T) :
    eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal T := by
  have hnegRep : ((-u).val.fst : E 2 → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun x => -u.val.fst x := Lp.coeFn_neg u.val.fst
  have hb : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖u.val.fst x‖ ≤ T := by
    filter_upwards [hu, hn, hnegRep] with x hx hy hz
    rw [hz] at hy
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hy], hx⟩
  simpa only [TopologicalSpace.Opens.coe_mk, ENNReal.toReal_top, inv_zero,
    ENNReal.rpow_zero, one_mul] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞))
      (Lp.aestronglyMeasurable u.val.fst) hb

/-- Both signs of the equation give the plane I02 essential-supremum estimate
in normalized forcing norms, with both constants selected before the PDE data. -/
theorem section5_linfty_i02_plane_exists_normalized_norm_bound :
    let m := volume.restrict (Metric.ball (0 : E 2) 1)
    ∃ S : ℝ≥0, 0 < S ∧ ∃ D : ℝ, 0 < D ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
        (F : E 2 → E 2) (G : E 2 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal (D * ((S : ℝ) *
        ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) *
          (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal))) := by
  classical
  intro m
  exact section5_linfty_i02_plane_exists_positive_norm_bound.elim fun S hS =>
    hS.2.elim fun D hD => by
      refine ⟨S, hS.1, D, hD.1, ?_⟩
      intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
      let B : O 2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      let T : ℝ := D * ((S : ℝ) *
        ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) *
          (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal))
      have hupper : ∀ᵐ x ∂m, u.val.fst x ≤ T :=
        hD.2 ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
      have hneg0 := section5_linfty_plane_neg_h10 u hu0
      have hneg := section5_linfty_plane_neg_reduced ε γ hε hγ u F G hu
      have hFn : section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => -F x) < ⊤ := by
        simpa only [section5WeightedNorm, norm_neg] using hF
      have hGn : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) (fun x => -G x) < ⊤ := by
        simpa only [section5WeightedNorm, norm_neg] using hG
      have hFN : eLpNorm (fun x => ε⁻¹ • (-F x)) ∞ m = eLpNorm (fun x => ε⁻¹ • F x) ∞ m := by
        rw [show (fun x => ε⁻¹ • (-F x)) = -(fun x => ε⁻¹ • F x) from by
          funext x; simp only [Pi.neg_apply, smul_neg]]
        exact eLpNorm_neg _ _ _
      have hGN : eLpNorm (fun x => ε⁻¹ * (-G x)) 2 m =
          eLpNorm (fun x => ε⁻¹ * G x) 2 m := by
        rw [show (fun x => ε⁻¹ * (-G x)) = -(fun x => ε⁻¹ * G x) from by
          funext x; simp only [Pi.neg_apply, mul_neg]]
        exact eLpNorm_neg _ _ _
      have hlower : ∀ᵐ x ∂m, (-u).val.fst x ≤ T := by
        have hn := hD.2 ε γ σ s hε hγ hε1 hσ hs (-u) (fun x => -F x) (fun x => -G x) hneg0 hneg hFn hGn
        change ∀ᵐ x ∂m, (-u).val.fst x ≤ D * ((S : ℝ) *
          ((eLpNorm (fun x => ε⁻¹ • (-F x)) ∞ m).toReal * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) *
            (eLpNorm (fun x => ε⁻¹ * (-G x)) 2 m).toReal)) at hn
        simp only [hFN, hGN] at hn
        exact hn
      exact section5_linfty_plane_norm_le_of_both u T hupper hlower

end PaperFormalization.Internal

end
