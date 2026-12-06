module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic

/-! # The GT Corollary 8.11 proposition, as a premise

`section5_a01_gt811_smooth_statement` is the statement of Gilbarg–Trudinger Corollary 8.11 (the smoothness
of weak solutions of linear elliptic equations with smooth coefficients), stated for the
domains used here. It is only ever used as a hypothesis; nothing here asserts it. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The exact GT 8.11 source proposition, used only as a premise. -/
@[expose] def section5_a01_gt811_smooth_statement : Prop :=
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
∀ (n : ℕ), 2 ≤ n →
∀ (Ω : TopologicalSpace.Opens (E n)),
  (Ω : Set (E n)) ≠ Set.univ → IsConnected (Ω : Set (E n)) →
∀ (lam Λ ν : ℝ), 0 < lam → 0 ≤ Λ → 0 ≤ ν →
∀ (a : Fin n → Fin n → E n → ℝ) (b c : Fin n → E n → ℝ)
  (z f : E n → ℝ),
  (∀ i j : Fin n, MeasureTheory.AEStronglyMeasurable (a i j)
    (MeasureTheory.volume.restrict (Ω : Set (E n)))) →
  (∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (b i)
    (MeasureTheory.volume.restrict (Ω : Set (E n)))) →
  (∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (c i)
    (MeasureTheory.volume.restrict (Ω : Set (E n)))) →
  MeasureTheory.AEStronglyMeasurable z
    (MeasureTheory.volume.restrict (Ω : Set (E n))) →
  (∀ i j : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (a i j) (Ω : Set (E n))) →
  (∀ i : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (b i) (Ω : Set (E n))) →
  (∀ i : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (c i) (Ω : Set (E n))) →
  ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) z (Ω : Set (E n)) →
  ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f (Ω : Set (E n)) →
  (∀ x ∈ (Ω : Set (E n)), ∀ ξ : E n,
    lam * ‖ξ‖ ^ 2 ≤ Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => a i j x * ξ i * ξ j))) →
  (∀ x ∈ (Ω : Set (E n)),
    Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |a i j x| ^ 2)) ≤ Λ ^ 2) →
  (∀ x ∈ (Ω : Set (E n)),
    lam ^ (-2 : ℤ) * Finset.sum Finset.univ (fun i : Fin n =>
      (|b i x| ^ 2 + |c i x| ^ 2)) + lam ^ (-1 : ℤ) * |z x| ≤ ν ^ 2) →
∀ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
  MeasureTheory.LocallyIntegrableOn f (Ω : Set (E n)) MeasureTheory.volume →
  (∀ i : Fin n, MeasureTheory.LocallyIntegrableOn
    (fun x => Finset.sum Finset.univ (fun j : Fin n => a i j x * u.val.snd x j) +
      b i x * u.val.fst x) (Ω : Set (E n)) MeasureTheory.volume) →
  MeasureTheory.LocallyIntegrableOn
    (fun x => Finset.sum Finset.univ (fun i : Fin n => c i x * u.val.snd x i) +
      z x * u.val.fst x) (Ω : Set (E n)) MeasureTheory.volume →
  (∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (Ω : Set (E n)) →
    MeasureTheory.Integrable (fun x =>
      Finset.sum Finset.univ (fun i : Fin n =>
        (Finset.sum Finset.univ (fun j : Fin n => a i j x * u.val.snd x j) +
          b i x * u.val.fst x) * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) -
      (Finset.sum Finset.univ (fun i : Fin n => c i x * u.val.snd x i) +
        z x * u.val.fst x) * ψ x)
      (MeasureTheory.volume.restrict (Ω : Set (E n))) ∧
    MeasureTheory.Integrable (fun x => -(f x * ψ x))
      (MeasureTheory.volume.restrict (Ω : Set (E n))) ∧
    MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (E n)))
      (fun x => Finset.sum Finset.univ (fun i : Fin n =>
        (Finset.sum Finset.univ (fun j : Fin n => a i j x * u.val.snd x j) +
          b i x * u.val.fst x) * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) -
      (Finset.sum Finset.univ (fun i : Fin n => c i x * u.val.snd x i) +
        z x * u.val.fst x) * ψ x) =
    MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (E n)))
      (fun x => -(f x * ψ x))) →
  ∃ v : E n → ℝ,
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) v (Ω : Set (E n)) ∧
    Filter.EventuallyEq (MeasureTheory.ae
      (MeasureTheory.volume.restrict (Ω : Set (E n)))) v u.val.fst

end PaperFormalization.Internal

end
