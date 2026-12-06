module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Dong Corollary 2.7 proposition, as a premise

`section3_dong27_laminate_statement` is the type of the declared input `Dong27Laminate` in
`PaperFormalization/External/Dong27Laminate.lean`, copied unchanged (the lines `let E := …` through
the conclusion). It is only ever used as a hypothesis; nothing here asserts it. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The exact Dong (2012) Corollary 2.7 scalar proposition, used only as a
premise. -/
@[expose] def section3_dong27_laminate_statement : Prop :=
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let pointSup := fun {n : ℕ} {F : Type} [NormedAddCommGroup F]
    (S : Set (E n)) (f : E n → F) =>
  ⨆ x : S, ENNReal.ofReal ‖f x‖
let holder := fun {n : ℕ} {F : Type} [NormedAddCommGroup F]
    (β : NNReal) (S : Set (E n)) (f : E n → F) =>
  ⨆ x : S, ⨆ y : S, ⨆ (_ : x ≠ y),
    ENNReal.ofReal (‖f x - f y‖ / dist (x : E n) (y : E n) ^ (β : ℝ))
let partialHolder := fun {n : ℕ} {F : Type} [NormedAddCommGroup F]
    (β : NNReal) (S : Set (E n)) (z : E n → ℝ) (f : E n → F) =>
  ⨆ x : S, ⨆ y : S, ⨆ (_ : x ≠ y), ⨆ (_ : z x = z y),
    ENNReal.ofReal (‖f x - f y‖ / dist (x : E n) (y : E n) ^ (β : ℝ))
∀ (d : ℕ) (β : NNReal) (hβ₀ : 0 < β) (hβ₁ : β < 1)
  (ν K : ℝ) (hν : 0 < ν) (hK : 0 < K) (M_A M_B : NNReal),
  ∃ N : ℝ, 0 < N ∧ ∀ (W : TopologicalSpace.Opens (E (d + 1)))
    (hW : (W : Set (E (d + 1))) = Metric.ball 0 1)
    (A : E (d + 1) → EuclideanSpace ℝ (Fin (d + 1) × Fin (d + 1)))
    (B b g : E (d + 1) → E (d + 1)) (c f : E (d + 1) → ℝ)
    (u : ↥(PaperFormalization.Sobolev.h1_subspace W)),
    let S := (W : Set (E (d + 1)))
    let S' := Metric.ball (0 : E (d + 1)) (1 / 2 : ℝ)
    let μ := MeasureTheory.volume.restrict S
    let z := fun x : E (d + 1) => x (Fin.last d)
    let horizontal := fun v : E (d + 1) =>
      (WithLp.toLp 2 (fun i : Fin d => v i.castSucc) : E d)
    let applyA := fun (x v : E (d + 1)) =>
      (WithLp.toLp 2 (fun α : Fin (d + 1) => ∑ j : Fin (d + 1), A x (α, j) * v j) : E (d + 1))
    MeasureTheory.AEStronglyMeasurable A μ → MeasureTheory.AEStronglyMeasurable B μ →
    MeasureTheory.AEStronglyMeasurable b μ → MeasureTheory.AEStronglyMeasurable c μ →
    MeasureTheory.AEStronglyMeasurable g μ → MeasureTheory.AEStronglyMeasurable f μ →
    (∀ x ∈ S, (∀ α j : Fin (d + 1), |A x (α, j)| ≤ ν⁻¹ ∧ |A x (α, j)| ≤ K) ∧
      ∀ ξ : E (d + 1), ν * ‖ξ‖ ^ 2 ≤
        ∑ α : Fin (d + 1), ∑ j : Fin (d + 1), A x (α, j) * ξ α * ξ j) →
    (∀ x ∈ S, (∀ α : Fin (d + 1), |B x α| ≤ K ∧ |b x α| ≤ K) ∧ |c x| ≤ K) →
    partialHolder β S z A ≤ (M_A : ENNReal) →
    partialHolder β S z B ≤ (M_B : ENNReal) →
    pointSup S g + partialHolder β S z g < (⊤ : ENNReal) →
    MeasureTheory.eLpNorm f ⊤ μ < (⊤ : ENNReal) →
    (∀ ψ : E (d + 1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S →
      (MeasureTheory.integral μ (fun x =>
        (fderiv ℝ ψ x) (applyA x (u.val.snd x) + u.val.fst x • B x - g x))) =
        MeasureTheory.integral μ (fun x =>
          ((∑ α : Fin (d + 1), b x α * u.val.snd x α) +
            c x * u.val.fst x - f x) * ψ x)) →
    ∃ (G : E (d + 1) → E (d + 1)) (V : E (d + 1) → ℝ),
      Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict S'))
      G (u.val.snd : E (d + 1) → E (d + 1)) ∧
      Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict S'))
      V (fun x => z (applyA x (u.val.snd x) + u.val.fst x • B x - g x)) ∧
      pointSup S' G + holder β S' (horizontal ∘ G) + holder β S' V ≤
        ENNReal.ofReal N *
          (pointSup S g + partialHolder β S z g + pointSup S f + MeasureTheory.eLpNorm u.val.fst 2 μ)

end PaperFormalization.Internal

end
