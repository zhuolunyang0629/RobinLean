module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The GT Theorem 8.22 proposition, as a premise

`section5_a03_gt822_holder_statement` is the statement of Gilbarg–Trudinger Theorem 8.22 (interior Hölder
continuity of weak solutions, with the oscillation estimate), stated for the domains
used here. It is only ever used as a hypothesis; nothing here
asserts it. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The exact GT 8.22 source proposition, used only as a premise. -/
@[expose] def section5_a03_gt822_holder_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (κ q τ : ℝ),
  0 < κ → (d : ℝ) < q → 0 ≤ τ →
  ∃ α : ℝ, 0 < α ∧
  ∀ (ν R₀ : ℝ), 0 ≤ ν → 0 < R₀ → ν * R₀ = τ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (lam Λ : ℝ), 0 < lam → 0 < Λ → Λ / lam = κ →
  ∀ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
  (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ →
  IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
  ∀ (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d))
    (b c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ),
  (∀ i j : Fin d, MeasureTheory.AEStronglyMeasurable
    (fun x => (A x (PiLp.single 2 j (1 : ℝ))) i)
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
  MeasureTheory.AEStronglyMeasurable b (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
  MeasureTheory.AEStronglyMeasurable c (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
  MeasureTheory.AEStronglyMeasurable z (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
  (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ (A x ξ)) →
  (∀ x ∈ Ω, (Finset.univ.sum fun i : Fin d => Finset.univ.sum fun j : Fin d =>
    ((A x (PiLp.single 2 j (1 : ℝ))) i) ^ 2) ≤ Λ ^ 2) →
  (∀ x ∈ Ω, lam⁻¹ ^ 2 * (‖b x‖ ^ 2 + ‖c x‖ ^ 2) +
    lam⁻¹ * |z x| ≤ ν ^ 2) →
  ∀ (u : ↥(PaperFormalization.Sobolev.h1_subspace Ω))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ),
  MeasureTheory.MemLp F (ENNReal.ofReal q) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
  MeasureTheory.MemLp G (ENNReal.ofReal (q / 2)) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
  MeasureTheory.LocallyIntegrableOn F (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume →
  MeasureTheory.LocallyIntegrableOn G (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume →
  MeasureTheory.LocallyIntegrableOn (fun x => A x (u.val.snd x) + u.val.fst x • b x)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume →
  MeasureTheory.LocallyIntegrableOn (fun x => inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume →
  (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 ψ →
    HasCompactSupport ψ → tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
    MeasureTheory.Integrable (fun x => fderiv ℝ ψ x (A x (u.val.snd x) + u.val.fst x • b x - F x))
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MeasureTheory.Integrable (fun x => (inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x - G x) * ψ x)
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (fun x => fderiv ℝ ψ x (A x (u.val.snd x) + u.val.fst x • b x - F x))) -
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (fun x => (inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x - G x) * ψ x)) = 0) →
  ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
    Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d))))) v u.val.fst ∧
    ContinuousOn v Ω ∧
    (∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ β K : NNReal, 0 < β ∧ HolderOnWith K β v (Metric.ball x r)) ∧
    ∀ y : EuclideanSpace ℝ (Fin d), Metric.ball y R₀ ⊆ Ω →
    ∀ R : ℝ, 0 < R → R ≤ R₀ →
      (⨆ x : Metric.ball y R, ⨆ w : Metric.ball y R,
        ENNReal.ofReal |v x - v w|) ≤
      ENNReal.ofReal (C * R ^ α) *
        (ENNReal.ofReal (R₀ ^ (-α)) *
          (⨆ x : Metric.ball y R₀, ENNReal.ofReal |v x|) +
        ENNReal.ofReal lam⁻¹ *
          (MeasureTheory.eLpNorm F (ENNReal.ofReal q) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
         ENNReal.ofReal lam⁻¹ *
          MeasureTheory.eLpNorm G (ENNReal.ofReal (q / 2)) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

end PaperFormalization.Internal

end
