module

public import PaperFormalization.Internal.Section5ReducedUniqueness
import PaperFormalization.Internal.Section5H10Linear
import PaperFormalization.Internal.Section5ReducedLinear
import PaperFormalization.Internal.Section5ReducedIdentity
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.CoerciveAffineMinimizer

/-! # Homogeneous replacement for the reduced weak equation

Coercive affine existence on the actual frozen H¹₀ subspace constructs the
homogeneous part. Subtraction preserves the original locally integrable forcing;
no additional forcing regularity is required.
-/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The frozen zero-boundary predicate is a closed real submodule. -/
theorem section5_exists_h10_closed_submodule (d : ℕ) (B : O d) :
    ∃ Z : ClosedSubmodule ℝ ↥(Sobolev.h1_subspace B),
      ∀ u, u ∈ Z ↔ section5_mem_h10 B u := by
  have hz : section5_mem_h10 B (0 : ↥(Sobolev.h1_subspace B)) := by
    apply subset_closure
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_, ?_⟩
    · simp only [tsupport_zero, Set.empty_subset]
    · change (fun _ : E d => 0) =ᵐ[volume.restrict (B : Set (E d))]
        (0 : Lp ℝ 2 (volume.restrict (B : Set (E d))))
      exact (Lp.coeFn_zero ℝ 2 (volume.restrict (B : Set (E d)))).symm
  refine ⟨{ carrier := {u | section5_mem_h10 B u}
            zero_mem' := hz
            add_mem' := ?_
            smul_mem' := ?_
            isClosed' := isClosed_closure }, fun _ => Iff.rfl⟩
  · intro u v hu hv
    change section5_mem_h10 B (u + v)
    simpa only [one_smul] using section5_h10_linear d B u v 1 1 hu hv
  · intro c u hu
    change section5_mem_h10 B (c • u)
    simpa only [zero_smul, add_zero] using section5_h10_linear d B u 0 c 0 hu hz

/-- Annihilation of H¹₀ supplies all clauses of the homogeneous weak equation. -/
theorem section5_reduced_homogeneous_of_energy (d : ℕ) (R ε γ : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hγ : 0 < γ)
    (A : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (hA : ∀ u v, A u v =
      (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
      (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst)
    (v : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩))
    (hv : ∀ z, section5_mem_h10 ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ z →
      A v z = 0) :
    section5_is_reduced_solution ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ v (fun _ => 0) (fun _ => 0) := by
  let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hid : ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball 0 R →
      (∫ t, (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • v.val.snd t - 0)
        ∂volume.restrict (Metric.ball 0 R)) +
      (∫ t, (2 * γ⁻¹ * v.val.fst t + 0 + 0) * ψ t
        ∂volume.restrict (Metric.ball 0 R)) = 0 := by
    intro ψ hψ hc hsub
    exact (exists_linearMap_testFunction_h1_subspace B).elim fun e he => by
      let φ : TestFunction (⊤ : O d) ℝ ⊤ := ⟨ψ, hψ, hc, by simp⟩
      have hrep : ψ =ᵐ[volume.restrict (Metric.ball 0 R)] (e φ).val.fst :=
        (he.1 φ).1.symm
      have hz : section5_mem_h10 B (e φ) :=
        subset_closure ⟨ψ, hψ, hc, hsub, hrep⟩
      have heq := (section5_reduced_energy_test d R ε γ A hA v (e φ) ψ hψ hrep).symm.trans
        (hv (e φ) hz)
      simpa only [one_mul, sub_zero, add_zero] using heq
  have h := section5_reduced_from_combined_identity d R ε 1 γ hR hε zero_lt_one hγ v
    (fun _ => 0) (fun _ => 0) (fun _ => 0) MemLp.zero MemLp.zero
    locallyIntegrableOn_zero hid
  simpa only [add_zero] using h

/-- Subtracting a homogeneous solution preserves the original forcing. -/
theorem section5_reduced_sub_homogeneous (d : ℕ) (B : O d) (ε γ : ℝ)
    (hε : 0 < ε) (hγ : 0 < γ)
    (u v : ↥(Sobolev.h1_subspace B)) (F : E d → E d) (G : E d → ℝ)
    (hu : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G)
    (hv : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ v
      (fun _ => 0) (fun _ => 0)) :
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ (u - v) F G := by
  have h := section5_reduced_linear d B ε 1 γ hε zero_lt_one hγ u v F
    (fun _ => 0) G (fun _ => 0) 1 (-1) hu hv
  have huv : (1 : ℝ) • u + (-1 : ℝ) • v = u - v := by
    simp only [one_smul, neg_one_smul, sub_eq_add_neg]
  have hF : (fun t => (1 : ℝ) • F t + (-1 : ℝ) • (0 : E d)) = F := by
    funext t
    simp only [one_smul, smul_zero, add_zero]
  have hG : (fun t => (1 : ℝ) * G t + (-1 : ℝ) * 0) = G := by
    funext t
    simp only [one_mul, mul_zero, add_zero]
  have hforcing := congrArg₂
    (fun (Y : E d → E d) (Z : E d → ℝ) =>
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ
        ((1 : ℝ) • u + (-1 : ℝ) • v) Y Z) hF hG
  have hsolution := congrArg
    (fun z : ↥(Sobolev.h1_subspace B) =>
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ z F G) huv
  exact Eq.mp hsolution (Eq.mp hforcing h)

/-- Splitting a reduced solution into its homogeneous replacement and an H¹₀ part. -/
theorem section5_reduced_homogeneous_replacement : ∀ (d : ℕ) (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (F : E d → E d) (G : E d → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
  ∃ v w : ↥(Sobolev.h1_subspace B), u = v + w ∧ section5_mem_h10 B w ∧
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ v (fun _ => 0) (fun _ => 0) ∧
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ w F G := by
  intro d R ε γ hR hε hγ B u F G hu
  exact (section5_exists_reduced_energy_form d R ε γ hε).elim fun A hA =>
    (section5_exists_h10_closed_submodule d B).elim fun Z hZ =>
      (section5_reduced_energy_coercive d R ε γ hε hγ A hA).elim fun c hc => by
        have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖z‖ ^ 2 ≤ A z z :=
          ⟨c, hc.1, fun z => hc.2 z⟩
        exact (exists_unique_stationary_affine_of_coercive_on Z A hcoercive u).elim
          fun v hv _huniq => by
            have hvsol := section5_reduced_homogeneous_of_energy d R ε γ hR hε hγ A hA v
              (fun z hz => hv.2 ⟨z, (hZ z).mpr hz⟩)
            have hw : section5_mem_h10 B (u - v) := by
              have hneg := Z.toSubmodule.neg_mem hv.1
              rw [neg_sub] at hneg
              exact (hZ (u - v)).mp hneg
            refine ⟨v, u - v, ?_, hw, hvsol, ?_⟩
            · abel
            · exact section5_reduced_sub_homogeneous d B ε γ hε hγ u v F G hu hvsol

end PaperFormalization.Internal

end
