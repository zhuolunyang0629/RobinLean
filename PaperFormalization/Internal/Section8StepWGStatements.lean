module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section4C2Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # STEPW-G (Section 8): sub-contracts

Two analytic sub-contracts of `A52.s8_weighted_general_statement` (STEPW-G):

* S1 `section8_stepwg_linear_corrector_statement`: the linear corrector `ℓ(t) = ⟨p, t⟩` is an `H¹`
  function on `ball 0 r` solving the μ-normalised reduced equation with zero flux and forcing
  `(2 − 2γ⁻¹)⟨p, t⟩` (`div((ε + |t|²) p) = 2⟨p, t⟩`).
* S2 `section8_stepwg_fibre_path_statement`: along the tangential path `τ ↦ X(τ t, z)` the bound
  `|∇V| ≤ K (ε + |ξ|²)^{-s}` integrates to `|V(X(t,z)) − V(X(0,z))| ≤ (1+Λ)/(1−2s) · K |t|^{1−2s}`
  for `s < 1/2`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5

/-- S1. The linear corrector on a ball. -/
def section8_stepwg_linear_corrector_statement : Prop :=
  ∀ (d : ℕ) (r ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (p : EuclideanSpace ℝ (Fin d)), 0 < r →
  ∃ L : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
    (L.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 r)]
      (fun t => inner ℝ p t) ∧
    section5_is_reduced_solution
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ε 1 γ hε zero_lt_one hγ L
      (fun _ => 0) (fun t => (2 - 2 * γ⁻¹) * inner ℝ p t)

/-- S2. The fibre path bound. -/
def section8_stepwg_fibre_path_statement : Prop :=
  ∀ (n : ℕ) (R₀ Λ s ε K : ℝ), 0 < R₀ → 0 ≤ Λ → 0 ≤ s → s < 1 / 2 → 0 < ε → 0 ≤ K →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, ‖fderiv ℝ (h i).val t‖ ≤ Λ) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, 0 ≤ (h 0).val t - (h 1).val t) →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    DifferentiableAt ℝ V x) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ < R₀ / 2 → ∀ z ∈ Set.Ioo (-ε) ε,
    |V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) -
      V (a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
        -ε / 2 + (h 1).val 0 + (ε + (h 0).val 0 - (h 1).val 0) * (z + ε) / (2 * ε))))| ≤
      (1 + Λ) / (1 - 2 * s) * K * ‖t‖ ^ (1 - 2 * s)

end PaperFormalization.Internal

end
