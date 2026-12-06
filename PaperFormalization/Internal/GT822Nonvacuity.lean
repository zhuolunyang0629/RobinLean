module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

/-!
# Nonvacuity of the GT 8.22 input

All 26 pre-conclusion hypotheses of the GT 8.22 proposition are instantiated
at dimension 2, q = 4, the unit ball, identity principal coefficients, zero lower
coefficients/data and the actual zero H¹ element. Three additional conjuncts
instantiate the estimate's ball/radius premises at center zero and radius 1/2.
The target is copied from the proof-free proposition.
No external input is imported.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The exact GT 8.22 hypotheses hold for the actual zero H¹ solution on the unit ball. -/
theorem gt822_nonvacuity :
let d : ℕ := 2
let κ : ℝ := 2
let q : ℝ := 4
let τ : ℝ := 0
let ν : ℝ := 0
let R₀ : ℝ := 1 / 2
let lam : ℝ := 1
let Λ : ℝ := 2
let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) := fun _ => ContinuousLinearMap.id ℝ _
let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ => 0
let c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ => 0
let z : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => 0
let u : ↥(PaperFormalization.Sobolev.h1_subspace Ω) := 0
let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ => 0
let G : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => 0
let y : EuclideanSpace ℝ (Fin d) := 0
let R : ℝ := 1 / 2
2 ≤ d ∧
0 < κ ∧
(d : ℝ) < q ∧
0 ≤ τ ∧
0 ≤ ν ∧
0 < R₀ ∧
ν * R₀ = τ ∧
0 < lam ∧
0 < Λ ∧
Λ / lam = κ ∧
(Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ ∧
IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
(∀ i j : Fin d, MeasureTheory.AEStronglyMeasurable
    (fun x => (A x (PiLp.single 2 j (1 : ℝ))) i)
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
MeasureTheory.AEStronglyMeasurable b (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
MeasureTheory.AEStronglyMeasurable c (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
MeasureTheory.AEStronglyMeasurable z (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
(∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d),
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ (A x ξ)) ∧
(∀ x ∈ Ω, (Finset.univ.sum fun i : Fin d => Finset.univ.sum fun j : Fin d =>
    ((A x (PiLp.single 2 j (1 : ℝ))) i) ^ 2) ≤ Λ ^ 2) ∧
(∀ x ∈ Ω, lam⁻¹ ^ 2 * (‖b x‖ ^ 2 + ‖c x‖ ^ 2) +
    lam⁻¹ * |z x| ≤ ν ^ 2) ∧
MeasureTheory.MemLp F (ENNReal.ofReal q) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
MeasureTheory.MemLp G (ENNReal.ofReal (q / 2)) (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
MeasureTheory.LocallyIntegrableOn F (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume ∧
MeasureTheory.LocallyIntegrableOn G (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume ∧
MeasureTheory.LocallyIntegrableOn (fun x => A x (u.val.snd x) + u.val.fst x • b x)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume ∧
MeasureTheory.LocallyIntegrableOn (fun x => inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) MeasureTheory.volume ∧
(∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 ψ →
    HasCompactSupport ψ → tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
    MeasureTheory.Integrable (fun x => fderiv ℝ ψ x (A x (u.val.snd x) + u.val.fst x • b x - F x))
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MeasureTheory.Integrable (fun x => (inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x - G x) * ψ x)
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (fun x => fderiv ℝ ψ x (A x (u.val.snd x) + u.val.fst x • b x - F x))) -
    (MeasureTheory.integral (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (fun x => (inner ℝ (c x) (u.val.snd x) + z x * u.val.fst x - G x) * ψ x)) = 0) ∧
Metric.ball y R₀ ⊆ Ω ∧
0 < R ∧
R ≤ R₀
 := by
  dsimp only
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hDu : (fun x => (0 : Sobolev.h1_subspace B).val.snd x) =ᵐ[μ]
      (fun _ => (0 : EuclideanSpace ℝ (Fin 2))) := by
    rw [show (0 : Sobolev.h1_subspace B).val.snd = 0 from rfl]
    exact Lp.coeFn_zero _ _ _
  have hproper : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≠ Set.univ := by
    intro h
    have hx : PiLp.single 2 (0 : Fin 2) (2 : ℝ) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [h]
      trivial
    norm_num [Metric.mem_ball, dist_zero_right] at hx
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    hproper, Metric.isConnected_ball (by norm_num),
    ?_, aestronglyMeasurable_const, aestronglyMeasurable_const,
    aestronglyMeasurable_const, ?_, ?_, ?_,
    MemLp.zero, MemLp.zero, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
    ?_, ?_, ?_, Metric.ball_subset_ball (by norm_num), by norm_num, le_rfl⟩
  · intro i j
    exact aestronglyMeasurable_const
  · intro _x _hx ξ
    simp only [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq,
      le_refl]
  · intro _x _hx
    norm_num [Fin.sum_univ_two, PiLp.single_apply]
  · intro _x _hx
    norm_num
  · simp only [ContinuousLinearMap.id_apply, smul_zero, add_zero]
    exact (0 : Sobolev.h1_subspace B).property.2.1
  · simp only [inner_zero_left, zero_mul, add_zero]
    exact locallyIntegrableOn_zero
  · intro ψ _hψ _hc _hs
    have hz : (fun x => fderiv ℝ ψ x ((0 : Sobolev.h1_subspace B).val.snd x)) =ᵐ[μ]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hDu] with x hx
      simp only [hx, map_zero]
    simp only [ContinuousLinearMap.id_apply, smul_zero, add_zero, sub_zero,
      inner_zero_left, zero_mul, MeasureTheory.integral_zero]
    exact ⟨(integrable_zero _ _ _).congr hz.symm, integrable_zero _ _ _,
      (integral_congr_ae hz).trans (integral_zero _ _)⟩


end PaperFormalization.Internal

end
