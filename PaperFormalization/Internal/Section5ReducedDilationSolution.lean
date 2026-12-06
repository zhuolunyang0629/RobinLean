module

public import PaperFormalization.Internal.Section5ReducedDilationTest
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Tactic.FieldSimp

/-! # Reduced solutions under the dilation

If `u` solves the weak reduced equation on `B_R` with parameter `ε` and forcing `F, G`, and `v`
has scalar part `u(R ·)` and gradient part `R (∇u)(R ·)` a.e. on `B_1`, then `v` solves it on
`B_1` with parameter `ε / R²` and forcing `R⁻¹ F(R ·)`, `G(R ·)`. Each test
function `ψ` on `B_1` is tested through `ψ(R⁻¹ ·)` on `B_R`; both integrals scale by `R⁻ᵈ`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- One test-function clause of the reduced equation, transported from `ψR` on `B_R` to
`ψ = ψR(R ·)` on `B_1`. -/
theorem section5_dilation_test_clause (d : ℕ) (R ε γ : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))))
    (v : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))))
    (F : E d → E d) (G : E d → ℝ)
    (hfst : (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => u.val.fst (R • t))
    (hsnd : (v.val.snd : E d → E d) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => R • u.val.snd (R • t))
    (ψ ψR : E d → ℝ) (hψpt : ∀ y, ψ y = ψR (R • y))
    (hD : ∀ y w, fderiv ℝ ψ y w = fderiv ℝ ψR (R • y) (R • w))
    (i1 : Integrable (fun t => (fderiv ℝ ψR t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t))
      (volume.restrict (Metric.ball (0 : E d) R)))
    (i2 : Integrable (fun t => (fderiv ℝ ψR t) (F t)) (volume.restrict (Metric.ball (0 : E d) R)))
    (i3 : Integrable (fun t => (2 * γ⁻¹ * u.val.fst t) * ψR t)
      (volume.restrict (Metric.ball (0 : E d) R)))
    (i4 : Integrable (fun t => G t * ψR t) (volume.restrict (Metric.ball (0 : E d) R)))
    (heq : (∫ t, (fderiv ℝ ψR t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t - F t)
        ∂volume.restrict (Metric.ball (0 : E d) R)) +
      (∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψR t
        ∂volume.restrict (Metric.ball (0 : E d) R)) = 0) :
    Integrable (fun t => (fderiv ℝ ψ t) ((ε / R ^ 2 + 1 * ‖t‖ ^ 2) • v.val.snd t))
      (volume.restrict (Metric.ball (0 : E d) 1)) ∧
    Integrable (fun t => (fderiv ℝ ψ t) (R⁻¹ • F (R • t)))
      (volume.restrict (Metric.ball (0 : E d) 1)) ∧
    Integrable (fun t => (2 * γ⁻¹ * v.val.fst t) * ψ t)
      (volume.restrict (Metric.ball (0 : E d) 1)) ∧
    Integrable (fun t => G (R • t) * ψ t) (volume.restrict (Metric.ball (0 : E d) 1)) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε / R ^ 2 + 1 * ‖t‖ ^ 2) • v.val.snd t - R⁻¹ • F (R • t))
        ∂volume.restrict (Metric.ball (0 : E d) 1)) +
      (∫ t, (2 * γ⁻¹ * v.val.fst t + G (R • t)) * ψ t
        ∂volume.restrict (Metric.ball (0 : E d) 1)) = 0 := by
  have hvec (y w : E d) :
      R • ((ε / R ^ 2 + 1 * ‖y‖ ^ 2) • R • w) = (ε + 1 * ‖R • y‖ ^ 2) • w := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    field_simp
  have e1 : (fun t => (fderiv ℝ ψ t) ((ε / R ^ 2 + 1 * ‖t‖ ^ 2) • v.val.snd t))
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => (fderiv ℝ ψR (R • t)) ((ε + 1 * ‖R • t‖ ^ 2) • u.val.snd (R • t)) := by
    filter_upwards [hsnd] with t ht
    rw [ht, hD, hvec]
  have e2 : (fun t => (fderiv ℝ ψ t) (R⁻¹ • F (R • t)))
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => (fderiv ℝ ψR (R • t)) (F (R • t)) := by
    filter_upwards with t
    rw [hD, smul_inv_smul₀ hR.ne']
  have e3 : (fun t => (2 * γ⁻¹ * v.val.fst t) * ψ t)
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => (2 * γ⁻¹ * u.val.fst (R • t)) * ψR (R • t) := by
    filter_upwards [hfst] with t ht
    rw [ht, hψpt]
  have e4 : (fun t => G (R • t) * ψ t) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => G (R • t) * ψR (R • t) := by
    filter_upwards with t
    rw [hψpt]
  have e5 : (fun t => (fderiv ℝ ψ t)
        ((ε / R ^ 2 + 1 * ‖t‖ ^ 2) • v.val.snd t - R⁻¹ • F (R • t)))
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => (fderiv ℝ ψR (R • t))
        ((ε + 1 * ‖R • t‖ ^ 2) • u.val.snd (R • t) - F (R • t)) := by
    filter_upwards [hsnd] with t ht
    rw [ht, hD, smul_sub, hvec, smul_inv_smul₀ hR.ne']
  have e6 : (fun t => (2 * γ⁻¹ * v.val.fst t + G (R • t)) * ψ t)
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => (2 * γ⁻¹ * u.val.fst (R • t) + G (R • t)) * ψR (R • t) := by
    filter_upwards [hfst] with t ht
    rw [ht, hψpt]
  refine ⟨(section5_dilation_integrable_ball d R hR i1).congr e1.symm,
    (section5_dilation_integrable_ball d R hR i2).congr e2.symm,
    (section5_dilation_integrable_ball d R hR i3).congr e3.symm,
    (section5_dilation_integrable_ball d R hR i4).congr e4.symm, ?_⟩
  rw [integral_congr_ae e5, integral_congr_ae e6,
    section5_dilation_integral_ball d R hR
      (fun x => (fderiv ℝ ψR x) ((ε + 1 * ‖x‖ ^ 2) • u.val.snd x - F x)),
    section5_dilation_integral_ball d R hR
      (fun x => (2 * γ⁻¹ * u.val.fst x + G x) * ψR x), ← smul_add, heq, smul_zero]

/-- The dilation `v = u(R ·)` of a reduced solution on `B_R` is a reduced solution on `B_1`
with parameter `ε / R²` and forcing `R⁻¹ F(R ·)`, `G(R ·)`. -/
theorem section5_dilation_reduced_solution (d : ℕ) (R ε γ : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hγ : 0 < γ) (hεR : 0 < ε / R ^ 2)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))))
    (v : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))))
    (F : E d → E d) (G : E d → ℝ)
    (hfst : (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => u.val.fst (R • t))
    (hsnd : (v.val.snd : E d → E d) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => R • u.val.snd (R • t))
    (hsol : section5_is_reduced_solution ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G) :
    section5_is_reduced_solution ⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩
      (ε / R ^ 2) 1 γ hεR zero_lt_one hγ v (fun t => R⁻¹ • F (R • t)) (fun t => G (R • t)) := by
  obtain ⟨hFloc, hGloc, htest⟩ := hsol
  have hG1 := section5_dilation_locallyIntegrableOn d R hR 1 hGloc
  simp only [one_smul] at hG1
  refine ⟨section5_dilation_locallyIntegrableOn d R hR R⁻¹ hFloc, hG1, ?_⟩
  intro ψ hψ hψc hψs
  obtain ⟨hψR, hψRc, hψRs⟩ := section5_dilation_test d R hR ψ hψ hψc hψs
  obtain ⟨i1, i2, i3, i4, heq⟩ := htest _ hψR hψRc hψRs
  exact section5_dilation_test_clause d R ε γ hR u v F G hfst hsnd ψ (fun x => ψ (R⁻¹ • x))
    (fun y => by simp only [inv_smul_smul₀ hR.ne'])
    (section5_dilation_fderiv_apply d R hR ψ hψ) i1 i2 i3 i4 heq

end PaperFormalization.Internal

end
