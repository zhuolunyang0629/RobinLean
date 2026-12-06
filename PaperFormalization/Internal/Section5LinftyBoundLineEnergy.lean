module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5LinftyBoundLineForcing
import PaperFormalization.Internal.Section5ReducedUniqueness
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-! # L1 testing for the one-dimensional reduced equation -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section5_linfty_line_smooth_weak_identity
    (d : ℕ) (B : O d) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace B)) (F : E d → E d) (G : E d → ℝ)
    (hu : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G)
    (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ (B : Set (E d))) :
    (∫ t, fderiv ℝ ψ t ((ε + ‖t‖ ^ 2) • u.val.snd t)
      ∂volume.restrict (B : Set (E d))) +
    (∫ t, (2 * γ⁻¹ * u.val.fst t) * ψ t ∂volume.restrict (B : Set (E d))) =
    (∫ t, fderiv ℝ ψ t (F t) ∂volume.restrict (B : Set (E d))) -
    (∫ t, G t * ψ t ∂volume.restrict (B : Set (E d))) := by
  rcases hu.2.2 ψ hψ hc hsub with ⟨hAu, hFψ, hUψ, hGψ, hid⟩
  simp only [one_mul, map_sub, add_mul] at hid hAu
  rw [integral_sub hAu hFψ, integral_add hUψ hGψ] at hid
  linarith only [hid]

private theorem section5_linfty_line_forcing_test
    (d : ℕ) (B : O d) (F : E d → E d) (G : E d → ℝ)
    (z : ↥(Sobolev.h1_subspace B)) (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hz : ψ =ᵐ[volume.restrict (B : Set (E d))] z.val.fst) :
    (∫ t, inner ℝ (F t) (z.val.snd t) ∂volume.restrict (B : Set (E d))) -
      (∫ t, G t * z.val.fst t ∂volume.restrict (B : Set (E d))) =
    (∫ t, fderiv ℝ ψ t (F t) ∂volume.restrict (B : Set (E d))) -
      (∫ t, G t * ψ t ∂volume.restrict (B : Set (E d))) := by
  have hg := ae_eq_gradient_of_h1_representative_of_contDiff z
    (hψ.of_le (by simp)) hz.symm
  congr 1
  · apply integral_congr_ae
    filter_upwards [hg] with t ht
    rw [ht, real_inner_comm, inner_gradient_left]
  · apply integral_congr_ae
    filter_upwards [hz] with t ht
    rw [ht]

private theorem section5_linfty_line_energy_form_on_h10
    (d : ℕ) (R ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (A : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (hA : ∀ u v, A u v =
      (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) + (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst)
    (L : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (F : E d → E d) (G : E d → ℝ)
    (hL : ∀ z, section5_mem_h10 ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ z → L z =
      (∫ t, inner ℝ (F t) (z.val.snd t) ∂volume.restrict (Metric.ball 0 R)) -
        (∫ t, G t * z.val.fst t ∂volume.restrict (Metric.ball 0 R)))
    (u : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩))
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (v : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩))
    (hv : section5_mem_h10 ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ v) : A u v = L v := by
  let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let S : Set ↥(Sobolev.h1_subspace B) := {z |
    ∃ ψ : E d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ (B : Set (E d)) ∧
      ψ =ᵐ[volume.restrict (B : Set (E d))] z.val.fst}
  have htest : S ⊆ {z | A u z = L z} := by
    intro z hz
    change A u z = L z
    exact hz.elim fun ψ hψ => by
      have hforcing := section5_linfty_line_forcing_test d B F G z ψ hψ.1 hψ.2.2.2
      have hweak := section5_linfty_line_smooth_weak_identity d B ε γ hε hγ u F G hu ψ
        hψ.1 hψ.2.1 hψ.2.2.1
      dsimp only [B, TopologicalSpace.Opens.coe_mk] at hforcing hweak
      rw [section5_reduced_energy_test d R ε γ A hA u z ψ hψ.1 hψ.2.2.2,
        hL z (subset_closure hz), hforcing]
      exact hweak
  have hclosed : IsClosed {z : ↥(Sobolev.h1_subspace B) | A u z = L z} :=
    isClosed_eq (A u).continuous L.continuous
  exact (closure_minimal htest hclosed) hv

private theorem section5_linfty_line_exists_flux_form
    (B : O 1) (F : E 1 → E 1) (hF : MemLp F 2 (volume.restrict (B : Set (E 1)))) :
    ∃ L : ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ, ∀ z,
      L z = ∫ x, inner ℝ (F x) (z.val.snd x) ∂volume.restrict (B : Set (E 1)) := by
  let D := (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  refine ⟨(innerSL ℝ (hF.toLp F)).comp D, ?_⟩
  intro z
  change inner ℝ (hF.toLp F) z.val.snd = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  exact congrArg (fun v : E 1 => inner ℝ v (z.val.snd x)) hx

private theorem section5_linfty_line_exists_forcing_form
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))]
    (F : E 1 → E 1) (G : E 1 → ℝ)
    (hF : MemLp F 2 (volume.restrict (B : Set (E 1))))
    (hG : Integrable G (volume.restrict (B : Set (E 1)))) :
    ∃ L : ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ, ∀ z,
      section5_mem_h10 B z → L z =
        (∫ x, inner ℝ (F x) (z.val.snd x) ∂volume.restrict (B : Set (E 1))) -
        (∫ x, G x * z.val.fst x ∂volume.restrict (B : Set (E 1))) := by
  exact (section5_linfty_line_exists_flux_form B F hF).elim fun LF hLF =>
    (section5_linfty_line_exists_scalar_form B G hG).elim fun LG hLG => by
      refine ⟨LF - LG, ?_⟩
      intro z hz
      change LF z - LG z = _
      exact congrArg₂ (fun a b : ℝ => a - b) (hLF z) (hLG z hz)

/-- The reduced identity extends to actual H10 tests with only L1 scalar forcing. -/
theorem section5_linfty_line_h10_energy_identity
    (R ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    let B : O 1 := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (u : ↥(Sobolev.h1_subspace B)) (F : E 1 → E 1) (G : E 1 → ℝ), MemLp F 2 (volume.restrict (Metric.ball 0 R)) →
      Integrable G (volume.restrict (Metric.ball 0 R)) →
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
      ∀ (v : ↥(Sobolev.h1_subspace B)), section5_mem_h10 B v →
    (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
      ∂volume.restrict (Metric.ball 0 R)) +
    (2 * γ⁻¹) * (∫ t, u.val.fst t * v.val.fst t ∂volume.restrict (Metric.ball 0 R)) =
    (∫ t, inner ℝ (F t) (v.val.snd t) ∂volume.restrict (Metric.ball 0 R)) -
    (∫ t, G t * v.val.fst t ∂volume.restrict (Metric.ball 0 R)) := by
  intro B u F G hF hG hu v hv
  have : IsFiniteMeasure (volume.restrict (B : Set (E 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact (section5_linfty_line_exists_forcing_form B F G hF hG).elim fun L hL =>
    (section5_exists_reduced_energy_form 1 R ε γ hε).elim fun A hA => by
      have hid := section5_linfty_line_energy_form_on_h10 1 R ε γ hε hγ A hA L F G hL u hu v hv
      have h := (hA u v).symm.trans (hid.trans (hL v hv))
      rw [L2.inner_def] at h
      dsimp only [B, TopologicalSpace.Opens.coe_mk] at h
      simpa only [Real.inner_apply] using h

end PaperFormalization.Internal

end
