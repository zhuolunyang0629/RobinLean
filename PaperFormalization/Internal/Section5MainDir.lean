module

public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5ReducedReplacement
public import PaperFormalization.Internal.Section5ReducedUniqueness
public import PaperFormalization.Internal.Section5ReducedIdentity
public import PaperFormalization.Internal.Section5ReducedIdentityIntegrability
public import PaperFormalization.Internal.SmoothH1Realization
public import PaperFormalization.Internal.CoerciveAffineMinimizer
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Distribution.TestFunction

/-! # The reduced Dirichlet problem on a ball (Theorems 1.1 / 1.5)

Lax–Milgram on the closed zero-boundary subspace `H¹₀` of the frozen `H¹` on `ball 0 R`: the reduced
energy form `∫ (ε + |t|²) ∇v · ∇w + 2γ⁻¹ ∫ v w` is bounded and coercive (`section5_exists_reduced_energy_form`,
`section5_reduced_energy_coercive`), the forcing `w ↦ -∫ G w` is bounded for `G ∈ L²`, and testing the
resulting identity with smooth compactly supported functions gives the frozen weak reduced equation
(`section5_reduced_from_combined_identity`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Lax–Milgram on a closed subspace: a form coercive on the whole space has, for every bounded functional, a
solution in the subspace tested against the subspace. -/
theorem exists_bilin_eq_on_closedSubmodule_of_coercive {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (Z : ClosedSubmodule ℝ X) (A : X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∃ c : ℝ, 0 < c ∧ ∀ u : X, c * ‖u‖ ^ 2 ≤ A u u) (ℓ : X →L[ℝ] ℝ) :
    ∃ z : X, z ∈ Z ∧ ∀ w : X, w ∈ Z → A z w = ℓ w := by
  obtain ⟨c, hc0, hc⟩ := hA
  let i : Z →L[ℝ] X := Z.toSubmodule.subtypeL
  let BZ : Z →L[ℝ] Z →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ Z X ℝ).flip i).comp (A.comp i)
  have hBZ : IsCoercive BZ := by
    refine ⟨c, hc0, fun z => ?_⟩
    have h1 := hc (z : X)
    have h2 : ‖(z : X)‖ = ‖z‖ := rfl
    calc
      c * ‖z‖ * ‖z‖ = c * ‖(z : X)‖ ^ 2 := by rw [h2, pow_two]; ring
      _ ≤ A z z := h1
      _ = BZ z z := rfl
  have hex := exists_unique_bilin_eq_of_isCoercive BZ hBZ (ℓ.comp i)
  obtain ⟨z, hz, -⟩ := hex
  exact ⟨(z : X), z.property, fun w hw => hz ⟨w, hw⟩⟩

/-- The bounded forcing functional `w ↦ -⟪g, w⟫` on the frozen `H¹`. -/
theorem section5_main_dir_forcing {d : ℕ} (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ ℓ : ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ, ∀ w : ↥(Sobolev.h1_subspace B), ℓ w = -inner ℝ g w.val.fst := by
  refine ⟨-((innerSL ℝ g).comp ((WithLp.fstL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL)),
    fun w => ?_⟩
  simp
  rfl

/-- The `L²` pairing with a smooth representative is the integral against it. -/
theorem section5_main_dir_inner {d : ℕ} {R : ℝ} (G ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : MemLp G 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (hrep : ψ =ᵐ[volume.restrict (Metric.ball 0 R)] f) :
    inner ℝ (hG.toLp G) f = ∫ t, G t * ψ t ∂volume.restrict (Metric.ball 0 R) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp, hrep] with t h1 h2
  rw [h1, ← h2, Real.inner_apply]

/-- Splitting the forcing integral. -/
theorem section5_main_dir_split {α : Type*} [MeasurableSpace α] {μ : Measure α} (a G ψ : α → ℝ)
    (ha : Integrable (fun t => a t * ψ t) μ) (hG : Integrable (fun t => G t * ψ t) μ) :
    ∫ t, (a t + G t + 0) * ψ t ∂μ = (∫ t, a t * ψ t ∂μ) + ∫ t, G t * ψ t ∂μ := by
  rw [← integral_add ha hG]
  congr 1
  funext t
  ring

/-- Testing the Lax–Milgram identity with smooth compactly supported functions. -/
theorem section5_main_dir_test_identity (d : ℕ) (R ε γ : ℝ)
    (A : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (hA : ∀ u v, A u v =
      (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
      (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : MemLp G 2 (volume.restrict (Metric.ball 0 R)))
    (z : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩))
    (hz : ∀ w, section5_mem_h10 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩ w →
      A z w = -inner ℝ (hG.toLp G) w.val.fst) :
    ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball 0 R →
      (∫ t, (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • z.val.snd t - (0 : EuclideanSpace ℝ (Fin d)))
        ∂volume.restrict (Metric.ball 0 R)) +
      (∫ t, (2 * γ⁻¹ * z.val.fst t + G t + 0) * ψ t ∂volume.restrict (Metric.ball 0 R)) = 0 := by
  intro ψ hψ hc hsub
  have hEx := exists_linearMap_testFunction_h1_subspace
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
  obtain ⟨e, he⟩ := hEx
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨ψ, hψ, hc, by simp⟩
  have hrep : ψ =ᵐ[volume.restrict (Metric.ball 0 R)] (e φ).val.fst := (he.1 φ).1.symm
  have hmem : section5_mem_h10 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Metric.isOpen_ball⟩ (e φ) :=
    subset_closure ⟨ψ, hψ, hc, hsub, hrep⟩
  have heq := (section5_reduced_energy_test d R ε γ A hA z (e φ) ψ hψ hrep).symm.trans (hz (e φ) hmem)
  rw [section5_main_dir_inner G ψ hG _ hrep] at heq
  rw [section5_main_dir_split _ G ψ (section5_integrable_memLp_mul_test hψ hc
      ((Lp.memLp z.val.fst).const_mul (2 * γ⁻¹))) (section5_integrable_memLp_mul_test hψ hc hG)]
  simp only [one_mul, sub_zero]
  rw [← add_assoc, heq, neg_add_cancel]

/-- For `G ∈ L²(ball 0 R)` the reduced equation with `μ = 1`, `F = 0` and forcing `G` has a solution in
the frozen `H¹₀(ball 0 R)`. -/
theorem section5_reduced_dirichlet_exists : reduced_dirichlet_exists_statement := by
  intro d R ε γ hR hε hγ B G hG
  have hAex := section5_exists_reduced_energy_form d R ε γ hε
  obtain ⟨A, hA⟩ := hAex
  have hZex := section5_exists_h10_closed_submodule d B
  obtain ⟨Z, hZ⟩ := hZex
  have hcex := section5_reduced_energy_coercive d R ε γ hε hγ A hA
  have hℓex := section5_main_dir_forcing B (hG.toLp G)
  obtain ⟨ℓ, hℓ⟩ := hℓex
  have hex := exists_bilin_eq_on_closedSubmodule_of_coercive Z A hcex ℓ
  obtain ⟨z, hzZ, hzA⟩ := hex
  have hz : ∀ w, section5_mem_h10 B w → A z w = -inner ℝ (hG.toLp G) w.val.fst :=
    fun w hw => (hzA w ((hZ w).mpr hw)).trans (hℓ w)
  have hid := section5_main_dir_test_identity d R ε γ A hA G hG z hz
  have key := section5_reduced_from_combined_identity d R ε 1 γ hR hε zero_lt_one hγ z
    (fun _ => 0) G (fun _ => 0) MemLp.zero hG locallyIntegrableOn_zero hid
  have hG' : (fun t => G t + 0) = G := funext fun t => add_zero (G t)
  rw [hG'] at key
  exact ⟨z, (hZ z).mp hzZ, key⟩

end PaperFormalization.Internal

end
