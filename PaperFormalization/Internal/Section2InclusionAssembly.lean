module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.EvansC1Boundary
public import PaperFormalization.Frozen.DongLiW1p
public import PaperFormalization.Frozen.DongLiW1pNorm
public import PaperFormalization.Frozen.DongLiWeakIdentity
public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import PaperFormalization.Frozen.DongLiDualNorm
public import PaperFormalization.Internal.DongLiC1BetaGeometry
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import PaperFormalization.Frozen.DongLiBoundaryDatum
public import PaperFormalization.Internal.Section2RegHelpers
public import PaperFormalization.Internal.Section2RegHelpersTraceContraction
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section2NormMean
public import PaperFormalization.Internal.Section2NormExtension
public import PaperFormalization.Internal.Section2RegSupNorms
public import PaperFormalization.Internal.Section2RigidSets
public import PaperFormalization.Internal.Section2RigidMeasures
public import PaperFormalization.Internal.Section2RigidHolder
public import PaperFormalization.Internal.Section2RegRigidCalculusWeakGradient
public import PaperFormalization.Internal.DongLiSuppliedH1
public import PaperFormalization.Internal.Section2RegMorrey
public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import PaperFormalization.Internal.Section2InclusionNodesBoundaryData
public import PaperFormalization.Internal.Section2InclusionNodesMeanRestoration
public import PaperFormalization.Internal.Section2InclusionAssemblyGlue
public import PaperFormalization.Internal.Section2InclusionSolSmoothTests

import PaperFormalization.Internal.Section2InclusionSolFlux
import PaperFormalization.Internal.Section2InclusionSolE1

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => section2_a32_space n
local notation "𝒪" n:arg => section2_a32_opens n
local notation "a32Surface" n:arg => section2_a32_surface n

theorem section2_preliminary_inclusion_holder_of_nodes
    (hInclusion : ∀ (n : ℕ) (hn : 2 ≤ n) (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n)
      (hΩb : Bornology.IsBounded (Ω : Set (𝔼 n)))
      (hΩL : Geometry.has_lipschitz_boundary Ω)
      (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
      (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
      (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)),
        ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
      (φ : Lp ℝ 2 (a32Surface Ω))
      (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
      is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
      let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
      let V : 𝒪 n := D 0 ⊔ D 1
      let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
      let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
      let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
      let Tp := boundary_trace n hn U geom.1.1 geom.1.2
      let Tm := boundary_trace n hn V geom.2.1 geom.2.2
      ∀ i : Fin 2,
        let hb : Bornology.IsBounded (D i : Set (𝔼 n)) := hΩb.subset (hDin i)
        let Ti := boundary_trace n hn (D i) hb (hDL i)
        let q : 𝔼 n → ℝ := fun x => (Tp up x - Tm um x) / (k i * γ)
        ∃ ui : ↥(Sobolev.h1_subspace (D i)),
          (ui.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (D i : Set (𝔼 n))] u.val.snd.fst ∧
          (ui.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (D i : Set (𝔼 n))] u.val.snd.snd ∧
          (Ti ui : 𝔼 n → ℝ) =ᵐ[a32Surface (D i)] (Tm um : 𝔼 n → ℝ) ∧
          MemLp q 2 (a32Surface (D i)) ∧
          (∀ w : ↥(Sobolev.h1_subspace (D i)),
            (∫ x, inner ℝ (ui.val.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (𝔼 n))) =
              ∫ x, q x * Ti w x ∂a32Surface (D i)) ∧
          (∫ x, q x ∂a32Surface (D i)) = 0)
    (hFluxLinf : ∀ (n : ℕ) (hn : 2 ≤ n) (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n)
      (hΩb : Bornology.IsBounded (Ω : Set (𝔼 n)))
      (hΩL : Geometry.has_lipschitz_boundary Ω)
      (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
      (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
      (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)),
        ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y)
      (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
      (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
      (φ : Lp ℝ 2 (a32Surface Ω))
      (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
      is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
      let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
      let V : 𝒪 n := D 0 ⊔ D 1
      let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
      let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
      let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
      let Tp := boundary_trace n hn U geom.1.1 geom.1.2
      let Tm := boundary_trace n hn V geom.2.1 geom.2.2
      ∀ i : Fin 2,
        eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ)) ∞ (a32Surface (D i)) ≤
          ENNReal.ofReal (2 / (k i * γ)) * eLpNorm φ ∞ (a32Surface Ω))
    (hFixedPair : ∀ (_hE1 : dongli_thm26_identity_statement)
      (_hE2 : section2_evans_morrey_statement) (n : ℕ), 2 ≤ n →
      ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : Fin 2 → 𝒪 n),
      (∀ i, Bornology.IsBounded (B i : Set (𝔼 n))) →
      (∀ i, IsConnected (B i : Set (𝔼 n))) →
      (∀ i, section2_has_c1beta_boundary β (B i)) →
      ∃ A : Fin 2 → ℝ, (∀ i, 0 < A i) ∧
      ∀ (R : Fin 2 → 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n),
        (∀ i, (D i : Set (𝔼 n)) = (fun x => R i x + a i) '' (B i : Set (𝔼 n))) →
        ∀ (i : Fin 2) (u : ↥(Sobolev.h1_subspace (D i))) (q : 𝔼 n → ℝ),
          MemLp q ∞ (a32Surface (D i)) → (∫ x, q x ∂a32Surface (D i)) = 0 →
          (∀ ψ : dongli_smooth_tests n,
            (∫ x in (D i : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
              ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂a32Surface (D i)) →
          ∃ v : 𝔼 n → ℝ,
            ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
            v =ᵐ[volume.restrict (D i : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
            Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
              ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i))) :
    ∀ (_hE1 : dongli_thm26_identity_statement)
      (_hE2 : section2_evans_morrey_statement),
    ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
      (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (B : Fin 2 → 𝒪 n)
      (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i)),
      ∃ C : ℝ, 0 < C ∧ ∀ (R : Fin 2 → 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n)
        (a : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n)
        (hplacement : ∀ i, (D i : Set (𝔼 n)) =
          (fun x => R i x + a i) '' (B i : Set (𝔼 n)))
        (Ω : 𝒪 n) (hΩ_bounded : Bornology.IsBounded (Ω : Set (𝔼 n)))
        (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
        (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
        (hD_inside : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
        (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
          ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
        (hΩ_domain : IsConnected (Ω : Set (𝔼 n)))
        (hD_domain : ∀ i, IsConnected (D i : Set (𝔼 n)))
        (hgap : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (𝔼 n)),
          ∀ y ∈ (D 1 : Set (𝔼 n)), η ≤ dist x y)
        (hΩ_c1β : section2_has_c1beta_boundary β Ω)
        (γ : ℝ) (hγ : 0 < γ) (hγ_lower : γ₀ ≤ γ)
        (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
        (φ : Lp ℝ 2 (a32Surface Ω)) (f : 𝔼 n → ℝ)
        (hf : f =ᵐ[a32Surface Ω] (φ : 𝔼 n → ℝ))
        (hf_c1β : section2BoundaryC1BetaNorm β (frontier (Ω : Set (𝔼 n))) f < ⊤)
        (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
        is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
          hD_inside hclearance hgap γ hγ k hk φ u →
        ∃ v : 𝔼 n → ℝ,
          v =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)]
            (u.val.snd.fst : 𝔼 n → ℝ) ∧
          ∀ i : Fin 2, ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
            Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
              ENNReal.ofReal (C / k i) * eLpNorm φ ∞ (a32Surface Ω) := by
  intro hE1 hE2
  intro n hn β hβ_pos hβ_lt γ₀ hγ₀ B hB_c1β
  by_cases hrealized : ∀ i, Bornology.IsBounded (B i : Set (𝔼 n)) ∧
      IsConnected (B i : Set (𝔼 n))
  · obtain ⟨A, hA, hFixed⟩ :=
      hFixedPair hE1 hE2 n hn β hβ_pos hβ_lt B
        (fun i => (hrealized i).1) (fun i => (hrealized i).2) hB_c1β
    let C : ℝ := 2 * max (A 0) (A 1) / γ₀
    have huniform := section2_uniform_constant A hA γ₀ hγ₀
    have hC : 0 < C := by simpa [C] using huniform.1
    refine ⟨C, hC, ?_⟩
    intro R a D hplacement Ω hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hΩ_domain hD_domain hgap hΩ_c1β γ hγ hγ_lower k hk φ f hf
      hf_c1β u hsol
    have hFixedAt := hFixed R a D hplacement
    let F : ℝ≥0∞ := eLpNorm φ ∞ (a32Surface Ω)
    have hF : F < ⊤ := by
      simpa [F] using section2_boundary_data_finite n hn β Ω hΩ_lipschitz
        φ f hf hf_c1β
    let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
    let V : 𝒪 n := D 0 ⊔ D 1
    let geom := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    let Tp := boundary_trace n hn U geom.1.1 geom.1.2
    let Tm := boundary_trace n hn V geom.2.1 geom.2.2
    have hFluxData := hInclusion n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hsol
    have hFluxBound := hFluxLinf n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain γ hγ
      k hk φ u hsol
    have hrep : ∀ i : Fin 2, ∃ v : 𝔼 n → ℝ,
        ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
        v =ᵐ[volume.restrict (D i : Set (𝔼 n))]
          (u.val.snd.fst : 𝔼 n → ℝ) ∧
        Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
          ENNReal.ofReal (C / k i) * F := by
      intro i
      let hb : Bornology.IsBounded (D i : Set (𝔼 n)) :=
        hΩ_bounded.subset (hD_inside i)
      let Ti := boundary_trace n hn (D i) hb (hD_lipschitz i)
      let q : 𝔼 n → ℝ := fun x => (Tp up x - Tm um x) / (k i * γ)
      obtain ⟨ui, huifst, _, _, hq2, hweak, hmean⟩ := hFluxData i
      have hboundq : eLpNorm q ∞ (a32Surface (D i)) ≤
          ENNReal.ofReal (2 / (k i * γ)) * F := by
        simpa [F, q, U, V, geom, up, um, Tp, Tm] using hFluxBound i
      have hqTop := section2_flux_memLp_top n (D i) q F
        (2 / (k i * γ)) hq2 hF hboundq
      have htest := section2_h02_smooth_tests n hn (D i) hb
        (hD_lipschitz i) ui q hq2 hweak
      obtain ⟨v, hvcont, hveq, hvbound⟩ :=
        hFixedAt i ui q hqTop hmean htest
      refine ⟨v, hvcont, hveq.trans huifst, ?_⟩
      calc
        Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
            ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i)) := hvbound
        _ ≤ ENNReal.ofReal (A i) *
              (ENNReal.ofReal (2 / (k i * γ)) * F) := by gcongr
        _ ≤ ENNReal.ofReal (C / k i) * F :=
          huniform.2 γ hγ_lower k hk F i
    obtain ⟨v, hv, hlocal⟩ := section2_inclusion_glue_estimates n β D
      hgap (u.val.snd.fst : 𝔼 n → ℝ)
      (fun i => ENNReal.ofReal (C / k i) * F) hrep
    refine ⟨v, hv, fun i => ⟨(hlocal i).1, ?_⟩⟩
    simpa [F] using (hlocal i).2
  · refine ⟨1, by norm_num, ?_⟩
    intro R a D hplacement Ω hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hΩ_domain hD_domain hgap hΩ_c1β γ hγ hγ_lower k hk φ f hf
      hf_c1β u hsol
    exact False.elim (section2_unrealizable_shapes n B hrealized R a D Ω
      hplacement hΩ_bounded hD_inside hD_domain)

end PaperFormalization.Internal

end
