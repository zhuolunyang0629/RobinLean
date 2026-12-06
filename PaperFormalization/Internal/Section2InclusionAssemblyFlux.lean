module

public import PaperFormalization.Internal.Section2InclusionAssembly
public import PaperFormalization.Internal.Section2InclusionPairEstimateNode

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => section2_a32_space n
local notation "𝒪" n:arg => section2_a32_opens n
local notation "a32Surface" n:arg => section2_a32_surface n

theorem section2_preliminary_inclusion_holder_of_flux_nodes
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
          ENNReal.ofReal (2 / (k i * γ)) * eLpNorm φ ∞ (a32Surface Ω)) :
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
  exact (section2_preliminary_inclusion_holder_of_nodes hInclusion hFluxLinf
    section2_fixed_shape_pair_estimate) hE1 hE2

end PaperFormalization.Internal

end
