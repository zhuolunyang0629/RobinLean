module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The first-mode projection part 1: sub-contracts and the first-mode functions

Definitions used by the split of `t7_first_mode_statement` into its parts:
the sphere measure `P = section5SphereProbability (n−1) _ 1`, the first spherical modes
`W(r) = ∫ V(rξ)ξ₁ dP`, `a(r) = ∫ ⟪ξ,F(rξ)⟫ξ₁ dP`, `f(r) = ∫ F(rξ)₁ dP`, the test profile `η(s) = ψ(√s)/√s`
(`Φ(t) = η(|t|²)t₁ = ψ(|t|)t₁/|t|`) and the radial profile `m` of `div((ε+|t|²)∇Φ) − 2γ⁻¹Φ = t₁ m(|t|²)`.
Contracts only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The normalized sphere measure on `S^{n−2} ⊂ ℝ^{n−1}` (`n = 2`: the two points `±1`). -/
noncomputable abbrev t7pP (n : ℕ) (hn : 2 ≤ n) : Measure (EuclideanSpace ℝ (Fin (n - 1))) :=
  section5SphereProbability (n - 1) (by omega) 1 zero_lt_one

/-- First spherical mode of a scalar function: `r ↦ ∫ f(rξ) ξ₁ dP(ξ)`. -/
noncomputable def t7p_mode (n : ℕ) (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (r : ℝ) : ℝ :=
  ∫ ξ, f (r • ξ) * ξ (t7j1 n hn) ∂(t7pP n hn)

/-- Radial first mode of a vector field: `r ↦ ∫ ⟪ξ, F(rξ)⟫ ξ₁ dP(ξ)`. -/
noncomputable def t7p_modeRad (n : ℕ) (hn : 2 ≤ n)
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ) : ℝ :=
  ∫ ξ, inner ℝ ξ (F (r • ξ)) * ξ (t7j1 n hn) ∂(t7pP n hn)

/-- Mean of the first component of a vector field: `r ↦ ∫ F(rξ)₁ dP(ξ)`. -/
noncomputable def t7p_meanFst (n : ℕ) (hn : 2 ≤ n)
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ) : ℝ :=
  ∫ ξ, F (r • ξ) (t7j1 n hn) ∂(t7pP n hn)

/-- `η(s) = ψ(√s)/√s`. -/
noncomputable def section7_proj_eta (ψ : ℝ → ℝ) : ℝ → ℝ := fun s => ψ (Real.sqrt s) / Real.sqrt s

/-- `m(s) = 4sη′ + 2η + (ε+s)((2n+2)η′ + 4sη″) − (2/γ)η`. -/
noncomputable def section7_proj_m (n : ℕ) (ε γ : ℝ) (η : ℝ → ℝ) (s : ℝ) : ℝ :=
  4 * s * deriv η s + 2 * η s +
    (ε + s) * ((2 * (n : ℝ) + 2) * deriv η s + 4 * s * deriv (deriv η) s) - (2 / γ) * η s

/-- The first-mode projection part 1, Cartesian step: the weak reduced equation (μ = 1) on `B₁ ⊂ ℝ^{n−1}`, tested with
`Φ(t) = η(|t|²)t₁` and with all derivatives moved onto `Φ` (`v̄ ∈ H¹` only):
`∫ V t₁ m(|t|²) = −∫ ∇Φ·F + ∫ G Φ`. -/
def t7_proj_cartesian_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (vb : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ vb F G →
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)] V →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
      (∫ t, V t * (t (t7j1 n hn) * section7_proj_m n ε γ (section7_proj_eta ψ) (‖t‖ ^ 2))) =
        -(∫ t, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) =>
              section7_proj_eta ψ (‖x‖ ^ 2) * x (t7j1 n hn)) t (F t)) +
          ∫ t, G t * (section7_proj_eta ψ (‖t‖ ^ 2) * t (t7j1 n hn))

/-- The first-mode projection part 1, the first-mode very weak identity (polar coordinates applied to the Cartesian step):
`∫₀¹ W [(ρψ′)′ − ρcψ] = ∫₀¹ r^{n−2} (−ψ′ a + ψ ((a − f)/r + g))`, with `W, a, f, g` the first modes of
`V, F, F, G`. `F, G` strongly measurable and bounded on `B₁` (every bounded representative works). -/
def t7_proj_identity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (vb : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (M : ℝ),
    section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ vb F G →
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)] V →
    ContinuousOn V (Metric.ball 0 1) →
    StronglyMeasurable F → StronglyMeasurable G →
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, ‖F t‖ ≤ M ∧ |G t| ≤ M) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 1 →
      ∫ r in Set.Ioo (0 : ℝ) 1, t7p_mode n hn V r *
          (deriv (fun r => r ^ (n - 2) * (ε + r ^ 2) * deriv ψ r) r -
            r ^ (n - 2) * (ε + r ^ 2) * (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * ψ r) =
        ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 2) *
          (-(deriv ψ r * t7p_modeRad n hn F r) +
            ψ r * ((t7p_modeRad n hn F r - t7p_meanFst n hn F r) / r + t7p_mode n hn G r))

end PaperFormalization.Internal

end
