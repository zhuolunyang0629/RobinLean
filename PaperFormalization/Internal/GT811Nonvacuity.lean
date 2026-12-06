module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

/-!
# A concrete instance of the GT 8.11 hypotheses

The identity operator on the two-dimensional open unit ball, with zero
lower-order coefficients, forcing and H¹ element, satisfies every premise
of the proof-free GT 8.11 proposition. The premise conjunction is copied mechanically
from it. This theorem proves no regularity input.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Internal

/-- All 22 instantiated premises of the GT 8.11 proposition hold for
identity coefficients and the actual zero H¹ element on the unit ball. -/
theorem gt811_candidate_nonvacuity :
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let n : ℕ := 2
let Ω : TopologicalSpace.Opens (E n) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
let lam : ℝ := 1
let Λ : ℝ := 2
let ν : ℝ := 0
let a : Fin n → Fin n → E n → ℝ := fun i j _ => if i = j then 1 else 0
let b : Fin n → E n → ℝ := fun _ _ => 0
let c : Fin n → E n → ℝ := fun _ _ => 0
let z : E n → ℝ := fun _ => 0
let f : E n → ℝ := fun _ => 0
let u : ↥(PaperFormalization.Sobolev.h1_subspace Ω) := 0
(2 ≤ n) ∧
((Ω : Set (E n)) ≠ Set.univ) ∧
(IsConnected (Ω : Set (E n))) ∧
(0 < lam) ∧
(0 ≤ Λ) ∧
(0 ≤ ν) ∧
((∀ i j : Fin n, MeasureTheory.AEStronglyMeasurable (a i j)
    (MeasureTheory.volume.restrict (Ω : Set (E n))))) ∧
((∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (b i)
    (MeasureTheory.volume.restrict (Ω : Set (E n))))) ∧
((∀ i : Fin n, MeasureTheory.AEStronglyMeasurable (c i)
    (MeasureTheory.volume.restrict (Ω : Set (E n))))) ∧
(MeasureTheory.AEStronglyMeasurable z
    (MeasureTheory.volume.restrict (Ω : Set (E n)))) ∧
((∀ i j : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (a i j) (Ω : Set (E n)))) ∧
((∀ i : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (b i) (Ω : Set (E n)))) ∧
((∀ i : Fin n, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (c i) (Ω : Set (E n)))) ∧
(ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) z (Ω : Set (E n))) ∧
(ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f (Ω : Set (E n))) ∧
((∀ x ∈ (Ω : Set (E n)), ∀ ξ : E n,
    lam * ‖ξ‖ ^ 2 ≤ Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => a i j x * ξ i * ξ j)))) ∧
((∀ x ∈ (Ω : Set (E n)),
    Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |a i j x| ^ 2)) ≤ Λ ^ 2)) ∧
((∀ x ∈ (Ω : Set (E n)),
    lam ^ (-2 : ℤ) * Finset.sum Finset.univ (fun i : Fin n =>
      (|b i x| ^ 2 + |c i x| ^ 2)) + lam ^ (-1 : ℤ) * |z x| ≤ ν ^ 2)) ∧
(MeasureTheory.LocallyIntegrableOn f (Ω : Set (E n)) MeasureTheory.volume) ∧
((∀ i : Fin n, MeasureTheory.LocallyIntegrableOn
    (fun x => Finset.sum Finset.univ (fun j : Fin n => a i j x * u.val.snd x j) +
      b i x * u.val.fst x) (Ω : Set (E n)) MeasureTheory.volume)) ∧
(MeasureTheory.LocallyIntegrableOn
    (fun x => Finset.sum Finset.univ (fun i : Fin n => c i x * u.val.snd x i) +
      z x * u.val.fst x) (Ω : Set (E n)) MeasureTheory.volume) ∧
((∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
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
      (fun x => -(f x * ψ x))))
:= by
  dsimp only
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hG : (fun x => (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x)
      =ᵐ[μ] (fun _ => (0 : EuclideanSpace ℝ (Fin 2))) :=
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 μ
  refine ⟨by norm_num, ?_, Metric.isConnected_ball zero_lt_one,
    by norm_num, by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = Set.univ at h
    have he : PiLp.single 2 (0 : Fin 2) (1 : ℝ) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [h]
      exact Set.mem_univ _
    simp [Metric.mem_ball, dist_eq_norm] at he
  · intro i j
    exact aestronglyMeasurable_const
  · intro i
    exact aestronglyMeasurable_const
  · intro i
    exact aestronglyMeasurable_const
  · exact aestronglyMeasurable_const
  · intro i j
    exact contDiffOn_const
  · intro i
    exact contDiffOn_const
  · intro i
    exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro x hx ξ
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, pow_two]
  · intro x hx
    norm_num [Fin.sum_univ_two]
  · intro x hx
    norm_num
  · exact locallyIntegrableOn_zero
  · intro i
    have hflux :
        (fun x => ∑ j : Fin 2, (if i = j then (1 : ℝ) else 0) *
            (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x j +
          0 * (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.fst x)
        =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hG] with x hx
      have hcoord (j : Fin 2) :
          (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x j = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) hx
      simp only [hcoord, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    exact LocallyIntegrableOn.congr hflux.symm locallyIntegrableOn_zero
  · simpa using (locallyIntegrableOn_zero (s := Metric.ball
      (0 : EuclideanSpace ℝ (Fin 2)) 1) (μ := volume) (ε'' := ℝ))
  · intro ψ _hψ _hc _hs
    have hleft :
        (fun x => (∑ i : Fin 2,
          ((∑ j : Fin 2, (if i = j then (1 : ℝ) else 0) *
              (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x j) +
            0 * (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.fst x) *
              (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) -
          ((∑ i : Fin 2, 0 *
              (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x i) +
            0 * (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.fst x) * ψ x)
        =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hG] with x hx
      have hcoord (j : Fin 2) :
          (0 : ↥(PaperFormalization.Sobolev.h1_subspace B)).val.snd x j = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) hx
      simp only [hcoord, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, sub_self]
    refine ⟨(integrable_zero _ ℝ μ).congr hleft.symm, ?_, ?_⟩
    · simp
    · simpa using integral_congr_ae hleft

end PaperFormalization.Internal

end
