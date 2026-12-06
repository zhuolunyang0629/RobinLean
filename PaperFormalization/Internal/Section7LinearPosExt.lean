module

public import PaperFormalization.Internal.Section7LinearPosOuter
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: the exterior energy inequality

The exterior Green identity for `v₊ = x_j` and the exterior clause of `u` tested with `ψ₊` give
`E₂(v - u, ψ) ≤ 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- `E₂(w, ψ) ≤ 0`. -/
theorem section7_linear_pos_ext_energy (n : ℕ) (hn : 2 ≤ n)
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
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u v w ψ : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hu : Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (hγ1 : 1 ≤ γ) (b : Fin 2 → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1)
    (hv2 : (v.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
        D 1), Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        : Set (EuclideanSpace ℝ (Fin n)))]
      fun _ => (1 : ℝ) • EuclideanSpace.single j (1 : ℝ))
    (hv3 : (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
        Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨v.val.fst,
        v.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => 1 * x j) (hv7 : ∀ i, ∀ᵐ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))), (Section2.boundary_trace n hn (D 0 ⊔ D 1
        : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry
        n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨v.val.snd,
        v.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x = b i * x j)
    (hw1 : (w.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
        D 1), Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        : Set (EuclideanSpace ℝ (Fin n)))] fun x => v.val.fst.snd x - u.val.fst.snd x)
    (hw3 : (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
        Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨w.val.fst,
        w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => (Section2.boundary_trace n hn (⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨v.val.fst, v.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨u.val.fst,
        u.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x) (hw4 : (Section2.boundary_trace n hn (D 0 ⊔
        D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry
        n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨w.val.snd,
        w.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((D 0 ⊔ D 1 :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))] fun x
        => (Section2.boundary_trace n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨v.val.snd, v.property.2⟩ :
        EuclideanSpace ℝ (Fin n) → ℝ) x - (Section2.boundary_trace n hn (D 0 ⊔ D 1 :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨u.val.snd,
        u.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x) (hψ3 : (Section2.boundary_trace n hn (⟨(Ω :
        Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨ψ.val.fst, ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))] fun x
        => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator (Section2.boundary_trace n hn
        (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D
        1), Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨w.val.fst, w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0)
        (hΩ0 : (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0
        : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨ψ.val.fst,
        ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set
        (EuclideanSpace ℝ (Fin n))))] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
    (hG1 : ∀ f : ↥(Sobolev.h1_subspace (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))),
      ∫ x in ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
          (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
          (f.val.snd x) j =
        (∫ x, (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
            Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
            TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D
            hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1
            (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
            hgap).1.2 f : EuclideanSpace ℝ (Fin n) → ℝ) x * (x j / 5)
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure
            (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) -
          ∑ i : Fin 2, ∫ x, (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
              closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff
              isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
              (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
              hclearance hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
              hD_lipschitz hD_inside hclearance hgap).1.2 f : EuclideanSpace ℝ (Fin n) → ℝ) x * x j
              ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure
              (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set
              (EuclideanSpace ℝ (Fin n))))) :
    (∫ x, inner ℝ (w.val.fst.snd x) (ψ.val.fst.snd x) ∂volume.restrict ((⟨(Ω : Set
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
          (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ≤ 0 := by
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
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let vp : ↥(Sobolev.h1_subspace U) := ⟨v.val.fst, v.property.1⟩
  let vm : ↥(Sobolev.h1_subspace V) := ⟨v.val.snd, v.property.2⟩
  let wp : ↥(Sobolev.h1_subspace U) := ⟨w.val.fst, w.property.1⟩
  let wm : ↥(Sobolev.h1_subspace V) := ⟨w.val.snd, w.property.2⟩
  let ψp : ↥(Sobolev.h1_subspace U) := ⟨ψ.val.fst, ψ.property.1⟩
  let ψm : ↥(Sobolev.h1_subspace V) := ⟨ψ.val.snd, ψ.property.2⟩
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hav : ∀ i, ∀ᵐ x ∂σ (D i), (Tplus vp : EuclideanSpace ℝ (Fin n) → ℝ) x = x j := fun i =>
    (((htrans _ _).1 hv3).2 i).mono fun x hx => hx.trans (one_mul _)
  have hint := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap k
  have cv2 := section7_linear_v_ext j (volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) (σ Ω)
      (fun i => σ (D i)) γ hγ hγ1 b hb0 hb1
    (v.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ψp.val.snd :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Tplus vp : EuclideanSpace ℝ (Fin n) →
        ℝ)
    (Tminus vm : EuclideanSpace ℝ (Fin n) → ℝ) (Tplus ψp : EuclideanSpace ℝ (Fin n) → ℝ) hv2 hav hv7
        (hG1 ψp) hΩ0
    (fun i => section7_linear_coord_nonneg_ae j (((htrans _ _).1 hψ3).2 i))
  exact section7_linear_energy_ext (volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) (fun i
      => σ (D i)) γ
    (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (v.val.fst.snd :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w.val.fst.snd :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψp.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Tplus up :
        EuclideanSpace ℝ (Fin n) → ℝ) (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) (Tplus vp :
        EuclideanSpace ℝ (Fin n) → ℝ)
    (Tminus vm : EuclideanSpace ℝ (Fin n) → ℝ) (Tplus wp : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus wm
        : EuclideanSpace ℝ (Fin n) → ℝ) (Tplus ψp : EuclideanSpace ℝ (Fin n) → ℝ)
    hw1 (fun i => ((htrans _ _).1 hw3).2 i) (fun i => (htrans _ _).2 hw4 i)
    (hint u ψp ψm 0).2.2.2.1 (hint v ψp ψm 0).2.2.2.1 (fun i => (hint u ψp ψm i).2.2.2.2.1)
    (fun i => (hint v ψp ψm i).2.2.2.2.1) (hu.2.1 ψp hΩ0) cv2

end PaperFormalization.Internal

end
