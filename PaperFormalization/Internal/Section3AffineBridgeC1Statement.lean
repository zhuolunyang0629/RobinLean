module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- Subtracting an affine function of the chart coordinates from a local Robin solution
gives a local Robin solution with explicitly shifted data (graphs only C¹). -/
@[expose] def section3_affine_bridge_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε γ R c₁ c₂ : ℝ),
    0 < ε → 0 < γ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  ∀ (A bₙ : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))),
  ∃ (w : ↥(Sobolev.h1_subspace W))
    (gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      w.val.fst x = u.val.fst x -
        (A + inner ℝ b (Q (x - a)).fst + bₙ * (Q (x - a)).snd)) ∧
    (∀ i : Fin 2, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gNew i t = g i t - A - inner ℝ b t -
        bₙ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then -inner ℝ b (gradient (h i) t) + bₙ
          else inner ℝ b (gradient (h i) t) - bₙ) /
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) ∧
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h gNew w

end PaperFormalization.Internal
