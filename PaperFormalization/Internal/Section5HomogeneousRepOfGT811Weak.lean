module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Mollify

/-! # Local integrability and the C¹-test weak identity for GT 8.11

For a homogeneous reduced solution `u ∈ H¹(B)`, `B = ball 0 R`, the GT 8.11
fluxes `Σ_j a^{ij} D_j u + b^i u` and `Σ_i c^i D_i u + z u` are locally
integrable on `B`, and the weak identity of the frozen reduced-solution
predicate (stated for C^∞ compactly supported tests) holds, in the exact
GT 8.11 form with `z = -2/γ` and `f = 0`, for every C¹ test with compact
support in `B`. Sign check: the frozen identity is
`∫ Dψ((ε + ‖t‖²)∇u) + ∫ 2γ⁻¹ u ψ = 0`, and GT's left side
`∫ Σ_i (Σ_j a^{ij} D_j u) D_i ψ - ∫ z u ψ` is the same integrand. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace PaperFormalization.Internal

/-- Local integrability of the principal GT fluxes. -/
theorem section5_a01_gt811_locallyIntegrableOn_flux {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
    (i : Fin d) :
    LocallyIntegrableOn (fun x =>
      ∑ j, section5_a01_gt811_coeff ε i j x * u.val.snd x j + 0 * u.val.fst x)
      (Metric.ball 0 R) volume := by
  have hsnd := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.snd)
  refine IntegrableOn.locallyIntegrableOn (s := Metric.ball 0 R) ?_
  exact (section5_a01_gt811_integrable_flux hε i hsnd).congr
    (ae_of_all _ fun x => (section5_a01_gt811_flux_eq ε i x (u.val.snd x) (u.val.fst x)).symm)

/-- Local integrability of the lower-order GT term. -/
theorem section5_a01_gt811_locallyIntegrableOn_lower {d : ℕ} {R : ℝ} (γ : ℝ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn (fun x => ∑ i, 0 * u.val.snd x i + -(2 * γ⁻¹) * u.val.fst x)
      (Metric.ball 0 R) volume := by
  have hfst := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.fst)
  refine IntegrableOn.locallyIntegrableOn (s := Metric.ball 0 R) ?_
  exact (hfst.const_mul (-(2 * γ⁻¹))).congr (ae_of_all _ fun x => by
    simp only [zero_mul, Finset.sum_const_zero, zero_add])

/-- The GT 8.11 weak identity for C¹ compactly supported tests in the ball. -/
theorem section5_a01_gt811_weak_identity {d : ℕ} {R ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
    (hu : Section5.section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ε 1 γ hε
      zero_lt_one hγ u (fun _ => 0) (fun _ => 0))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 R) :
    Integrable (fun x =>
        ∑ i, (∑ j, section5_a01_gt811_coeff ε i j x * u.val.snd x j + 0 * u.val.fst x) *
        (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) -
        (∑ i, 0 * u.val.snd x i + -(2 * γ⁻¹) * u.val.fst x) * ψ x)
      (volume.restrict (Metric.ball 0 R)) ∧
    Integrable (fun x => -(0 * ψ x)) (volume.restrict (Metric.ball 0 R)) ∧
    ∫ x, (∑ i, (∑ j, section5_a01_gt811_coeff ε i j x * u.val.snd x j + 0 * u.val.fst x) *
        (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) -
        (∑ i, 0 * u.val.snd x i + -(2 * γ⁻¹) * u.val.fst x) * ψ x)
      ∂volume.restrict (Metric.ball 0 R) =
    ∫ x, -(0 * ψ x) ∂volume.restrict (Metric.ball 0 R) := by
  have hsnd := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.snd)
  have hfst := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.fst)
  have hW := section5_a01_gt811_integrable_weight_smul hε hsnd
  have hh := hfst.const_mul (2 * γ⁻¹)
  have hid : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 R →
      (∫ t, (fderiv ℝ φ t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
        ∫ t, 2 * γ⁻¹ * u.val.fst t * φ t ∂volume.restrict (Metric.ball 0 R) = 0 := by
    intro φ hφ hφc hφs
    have h5 := (hu.2.2 φ hφ hφc hφs).2.2.2.2
    simpa only [sub_zero, add_zero, TopologicalSpace.Opens.coe_mk] using h5
  have hA := section5_a01_gt811_integrable_fderiv_apply hψ hc hW
  have hB := section5_a01_gt811_integrable_mul_test hψ.continuous hc hh
  have hC1 := section5_a01_gt811_weak_c1_of_smooth Metric.isOpen_ball hW hh hid hψ hc hs
  refine ⟨(hA.add hB).congr (ae_of_all _ fun x =>
    (section5_a01_gt811_integrand_eq ε γ (fderiv ℝ ψ x) x
    (u.val.snd x) (u.val.fst x) (ψ x)).symm), by simp, ?_⟩
  rw [integral_congr_ae (ae_of_all _ fun x => section5_a01_gt811_integrand_eq ε γ (fderiv ℝ ψ x) x
    (u.val.snd x) (u.val.fst x) (ψ x)), integral_add hA hB, hC1]
  simp

end PaperFormalization.Internal

end
