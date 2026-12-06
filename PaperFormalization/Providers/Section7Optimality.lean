module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Frozen.RadialODE
public import PaperFormalization.Frozen.RadialODEBounds
public import PaperFormalization.Frozen.CriticalRadialODE
public import PaperFormalization.Internal.Section7MainFinal
public import PaperFormalization.Internal.Section7LinearPos
public import PaperFormalization.Internal.Section5L56Assembly
public import PaperFormalization.Internal.Section5UHFinalAssembly
public import PaperFormalization.Internal.Section5ReducedDecayOfInputs
public import PaperFormalization.Internal.Section5HomogeneousDecayOfInputs
public import PaperFormalization.Internal.Section5ZeroModeOfGT811
public import PaperFormalization.Internal.Section5InhomogeneousRepOfGT822
public import PaperFormalization.Internal.Section5ZeroBoundaryScaled
public import PaperFormalization.Internal.Section3LocalEstimatesRootFinal
public import PaperFormalization.Internal.Section2InclusionHolderOfInputs
public import PaperFormalization.Internal.Section2LocalRegularityOfInputs
public import PaperFormalization.Internal.Section2ThickGap
public import PaperFormalization.Internal.Section2InclusionNeumannOfInputs
import PaperFormalization.External.GT811Smooth
import PaperFormalization.External.DYZ62Decay
import PaperFormalization.External.GT822Holder
import PaperFormalization.External.Dong27Laminate
import PaperFormalization.External.GT836Variable
import PaperFormalization.External.dongli_thm26_identity
import PaperFormalization.External.evans_morrey

/-!
# Theorem 1.2: proof provider (conditional on the External inputs)

Proof of the frozen theorem `PaperFormalization.Section7.main_thm` from `Internal.section7_main_thm_of_inputs`,
whose premises (Lemma 7.3, Lemma 5.6, Lemma 5.5, the Section 2 inclusion Hölder estimate, Theorem 3.1, GT 8.11 and the three radial-ODE results) are
discharged by the input-free Internal proof of Lemma 7.3, the provider terms of Lemma 5.6 / Lemma 5.5, the
sub-terms of the providers of the Section 2 inclusion Hölder estimate and Theorem 3.1, the External input GT 8.11 and the proved frozen
radial-ODE theorems. Within the import closure of this proof, only this module imports the External modules.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization

namespace PaperFormalization.Providers

theorem main_thm_result :
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (γ : ℝ) (hγ : 0 < γ),
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 / (4 * μ) →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / μ), Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 / μ + ε / 2 else -(1 / μ + ε / 2)) • eₙ) (1 / μ),
      Metric.isOpen_ball⟩
  ∀ (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ),
  (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] (fun x => x i₁) →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  let xp : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 - x iₙ ^ 2)
  let hgr : ℝ → ℝ := fun s => 1 / μ - Real.sqrt ((1 / μ) ^ 2 - s ^ 2)
  let narrow : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    {x ∈ U | xp x < 1 / μ ∧ -ε / 2 - hgr (xp x) < x iₙ ∧ x iₙ < ε / 2 + hgr (xp x) ∧ xp x < r}
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 v U ∧
    v =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (γ = 1 / μ → ENNReal.ofReal (1 / C * |Real.log ε|) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v)) ∧
    (1 / μ < γ → ENNReal.ofReal (1 / C * ε ^ ((α - 1) / 2)) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v)) :=
  Internal.section7_main_thm_of_inputs
    Internal.section7_linear_lower
    (Internal.section5_physical_reduction_of_inputs
      (Internal.section5_uniform_holder_of_inputs
        (Internal.section5_reduced_decay_of_inputs
          (Internal.section5_homogeneous_decay_of_inputs External.GT811Smooth External.DYZ62Decay)
          (Internal.section5_zero_mode_decay_of_gt811 External.GT811Smooth)
          (Internal.section5_inhomogeneous_continuous_representative_of_gt822 External.GT822Holder)
          Internal.section5_zero_boundary_scaled_bound)
        (Internal.section3_local_estimates_of_dong27 External.Dong27Laminate)
        (Internal.section2_preliminary_inclusion_holder_of_inputs External.dongli_thm26_identity External.evans_morrey)
        (Internal.section2_local_regularity_of_inputs External.GT836Variable External.dongli_thm26_identity
          External.evans_morrey)
        External.GT811Smooth
        (Internal.thick_gap_plus_phase_of_inputs External.GT836Variable External.dongli_thm26_identity
          External.evans_morrey)
        (Internal.inclusion_neumann_c1beta_of_inputs External.GT836Variable))
      (Internal.section2_preliminary_inclusion_holder_of_inputs External.dongli_thm26_identity External.evans_morrey))
    (Internal.section5_uniform_holder_of_inputs
      (Internal.section5_reduced_decay_of_inputs
        (Internal.section5_homogeneous_decay_of_inputs External.GT811Smooth External.DYZ62Decay)
        (Internal.section5_zero_mode_decay_of_gt811 External.GT811Smooth)
        (Internal.section5_inhomogeneous_continuous_representative_of_gt822 External.GT822Holder)
        Internal.section5_zero_boundary_scaled_bound)
      (Internal.section3_local_estimates_of_dong27 External.Dong27Laminate)
      (Internal.section2_preliminary_inclusion_holder_of_inputs External.dongli_thm26_identity External.evans_morrey)
      (Internal.section2_local_regularity_of_inputs External.GT836Variable External.dongli_thm26_identity
        External.evans_morrey)
      External.GT811Smooth
      (Internal.thick_gap_plus_phase_of_inputs External.GT836Variable External.dongli_thm26_identity
        External.evans_morrey)
      (Internal.inclusion_neumann_c1beta_of_inputs External.GT836Variable))
    (Internal.section2_preliminary_inclusion_holder_of_inputs External.dongli_thm26_identity External.evans_morrey)
    (Internal.section3_local_estimates_of_dong27 External.Dong27Laminate)
    External.GT811Smooth
    PaperFormalization.exists_unique_radial_ode_solution_with_bounds
    PaperFormalization.radial_ode_solution_lower_barrier_and_two_sided_bounds
    PaperFormalization.critical_radial_ode_identity_solution_unique

end PaperFormalization.Providers

end
