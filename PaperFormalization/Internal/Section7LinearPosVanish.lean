module

public import PaperFormalization.Internal.Section7LinearPosInt
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: vanishing of the test function

From `E₂ ≤ 0`, `E₃ ≤ 0`, `⟪∇w, ∇ψ⟫ = |∇ψ|²` and the jump inequality, `section2_energy_vanishing` and
`section2_piecewise_rigidity` give `ψ = 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- **Node L5 (energy).** Zero energy of the test function, hence `ψ = 0`. -/
theorem section7_linear_pos_vanish (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩc : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hDc : ∀ i, IsConnected (D i : Set
        (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n)
    (w ψ : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hψ1 : ∀ᵐ x ∂volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))), inner
        ℝ (w.val.fst.snd x) (ψ.val.fst.snd x) = ‖ψ.val.fst.snd x‖ ^ 2)
    (hψ2 : ∀ᵐ x ∂volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))), inner ℝ (w.val.snd.snd x) (ψ.val.snd.snd x) =
        ‖ψ.val.snd.snd x‖ ^ 2)
    (hψ3 : (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
        Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨ψ.val.fst,
        ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x
        j}.indicator (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure
        ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨w.val.fst,
        w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0) (hψ4 : (Section2.boundary_trace n hn
        (D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω
        D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.1
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).2.2 ⟨ψ.val.snd, ψ.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x
        j}.indicator (Section2.boundary_trace n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨w.val.snd, w.property.2⟩ :
        EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0) (hΩ0 : (Section2.boundary_trace n hn (⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨ψ.val.fst, ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] (fun _ : EuclideanSpace ℝ (Fin n) => (0 :
        ℝ)))
    (c2 : (∫ x, inner ℝ (w.val.fst.snd x) (ψ.val.fst.snd x) ∂volume.restrict ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, ((Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n)))
          \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
          : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
          hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1
          (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
          hgap).1.2 ⟨w.val.fst, w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (Section2.boundary_trace n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens
          (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
          hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded
          hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨w.val.snd, w.property.2⟩ :
          EuclideanSpace ℝ (Fin n) → ℝ) x) * (Section2.boundary_trace n hn (⟨(Ω : Set
          (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
          Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
          (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
          hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
          hclearance hgap).1.2 ⟨ψ.val.fst, ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ≤ 0)
    (c3 : (∑ i : Fin 2, ∫ x, k i * inner ℝ (w.val.snd.snd x) (ψ.val.snd.snd x) ∂volume.restrict (D i
        : Set (EuclideanSpace ℝ (Fin n)))) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, ((Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n)))
          \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
          : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
          hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1
          (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
          hgap).1.2 ⟨w.val.fst, w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (Section2.boundary_trace n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens
          (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
          hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded
          hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨w.val.snd, w.property.2⟩ :
          EuclideanSpace ℝ (Fin n) → ℝ) x) * (Section2.boundary_trace n hn (D 0 ⊔ D 1 :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
          hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.1
          (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
          hgap).2.2 ⟨ψ.val.snd, ψ.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ≤ 0) :
    (ψ.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n)))] 0 ∧ (ψ.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n)))] 0 := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := (⟨(Ω : Set
      (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := (D 0 ⊔ D 1 : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin n)))
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      hgap)
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2
  let wp : ↥(Sobolev.h1_subspace U) := ⟨w.val.fst, w.property.1⟩
  let wm : ↥(Sobolev.h1_subspace V) := ⟨w.val.snd, w.property.2⟩
  let ψp : ↥(Sobolev.h1_subspace U) := ⟨ψ.val.fst, ψ.property.1⟩
  let ψm : ↥(Sobolev.h1_subspace V) := ⟨ψ.val.snd, ψ.property.2⟩
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hint := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap k
  have key := section2_energy_vanishing (volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) (fun i
      => volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) (fun i => σ (D i)) γ hγ k hk
    (w.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ψp.val.snd :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ψm.val.snd :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Tplus wp : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus wm : EuclideanSpace ℝ (Fin n) → ℝ) (Tplus ψp :
        EuclideanSpace ℝ (Fin n) → ℝ) (Tminus ψm : EuclideanSpace ℝ (Fin n) → ℝ)
    hψ1 (fun i => ae_restrict_of_ae_restrict_of_subset (section7_linear_sub_sup D i) hψ2)
    (fun i => section7_linear_jump_ae _ (((htrans _ _).1 hψ3).2 i) ((htrans _ _).2 hψ4 i))
    (hint w ψp ψm 0).2.2.2.1 (fun i => (hint w ψp ψm i).2.2.2.2.2.1)
    (fun i => (hint w ψp ψm i).2.2.2.2.1) (fun i => (hint w ψp ψm i).2.2.2.2.2.2) c2 c3
  have hV0 : (ψ.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
    (ae_restrict_union_iff (D 0 : Set (EuclideanSpace ℝ (Fin n))) (D 1 : Set
        (EuclideanSpace ℝ (Fin n))) (fun x => ψ.val.snd.snd x = 0)).mpr
      ⟨key.2.1 0, key.2.1 1⟩
  exact section2_piecewise_rigidity n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap hΩc hDc ψ key.1 hV0 key.2.2 hΩ0

end PaperFormalization.Internal

end
