module

public import PaperFormalization.Internal.Section2PhaseFacts
public import PaperFormalization.Internal.ShiftedPositivePart
public import PaperFormalization.Internal.Section2MaximumPrincipleEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-! # Maximum principle for a finite boundary upper bound -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_maximum_principle_jump_of_eq (a b c d m : ℝ)
    (hc : c = max (a - m) 0) (hd : d = max (b - m) 0) :
    (c - d) ^ 2 ≤ (a - b) * (c - d) := by
  rw [hc, hd]
  exact shifted_pos_part_jump_ineq a b m

theorem section2_maximum_principle_finite_of_clauses
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ)
    (hφm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), φ x ≤ m)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let Tplus := boundary_trace n hn U g.1.1 g.1.2
    let Tminus := boundary_trace n hn V g.2.1 g.2.2
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    -- D5 clauses 1-3 verbatim
    (∀ᵐ x ∂σ Ω, Tplus up x ≤ φ x) →
    (∀ v : ↥(Sobolev.h1_subspace U),
      (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ v.val.fst x) →
      (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) ≤ 0) →
    (∀ w : ↥(Sobolev.h1_subspace V),
    (∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w.val.fst x) →
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) ≤ 0) →
    (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), u.val.fst.fst x ≤ m) ∧
      (∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))), u.val.snd.fst x ≤ m) := by
  intro U V σ g Tplus Tminus up um h1 h2 h3
  have hshift := exists_piecewise_shifted_positive_part n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap u m
  have hint := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap k u
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  exact hshift.elim fun w' hw => by
    rcases hw with ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩
    let vU : ↥(Sobolev.h1_subspace U) := ⟨w'.val.fst, w'.property.1⟩
    let vV : ↥(Sobolev.h1_subspace V) := ⟨w'.val.snd, w'.property.2⟩
    have hnnU : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ vU.val.fst x :=
      hw1.mono fun x hx => by
        show 0 ≤ w'.val.fst.fst x
        rw [hx]; exact le_max_right _ _
    have hnnV : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ vV.val.fst x :=
      hw4.mono fun x hx => by
        show 0 ≤ w'.val.snd.fst x
        rw [hx]; exact le_max_right _ _
    have hfr : ∀ᵐ x ∂σ Ω, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    have htU := (htrans _ _).1 hw3
    have htV := (htrans _ _).2 hw6
    have hΩ0 : (Tplus vU : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
      filter_upwards [htU.1, h1, hfr] with x hx hx1 hx2
      rw [hx]
      exact shifted_pos_part_le_zero_of_le (hx1.trans (hφm x hx2))
    have c2 := h2 vU hnnU hΩ0
    have c3 := h3 vV hnnV
    have hjump : ∀ i, ∀ᵐ x ∂σ (D i),
        ((Tplus vU : EuclideanSpace ℝ (Fin n) → ℝ) x - (Tminus vV : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ≤
          ((Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) x - (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) x) *
          ((Tplus vU : EuclideanSpace ℝ (Fin n) → ℝ) x - (Tminus vV : EuclideanSpace ℝ (Fin n) → ℝ) x) := fun i => by
      filter_upwards [htU.2 i, htV i] with x hx1 hx2
      exact section2_maximum_principle_jump_of_eq (Tplus up x) (Tminus um x)
        (Tplus vU x) (Tminus vV x) m hx1 hx2
    have hpairU : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ (u.val.fst.snd x) (w'.val.fst.snd x) = ‖w'.val.fst.snd x‖ ^ 2 :=
      hw2.mono fun x hx => by
        rw [hx]
        dsimp only
        split_ifs <;> simp
    have hpairV : ∀ i, ∀ᵐ x ∂volume.restrict ((D i : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ (u.val.snd.snd x) (w'.val.snd.snd x) = ‖w'.val.snd.snd x‖ ^ 2 := fun i => by
      have hsub : ((D i : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
        intro x hx
        fin_cases i
        · exact Or.inl hx
        · exact Or.inr hx
      refine ae_restrict_of_ae_restrict_of_subset hsub ?_
      exact hw5.mono fun x hx => by
        rw [hx]
        dsimp only
        split_ifs <;> simp
    have key := section2_energy_vanishing (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))
      (fun i => volume.restrict ((D i : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
      (fun i => σ (D i)) γ hγ k hk
      (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (w'.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (u.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (w'.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ)
      (Tplus vU : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus vV : EuclideanSpace ℝ (Fin n) → ℝ)
      hpairU hpairV hjump
      (hint vU vV 0).2.2.2.1 (fun i => (hint vU vV i).2.2.2.2.2.1)
      (fun i => (hint vU vV i).2.2.2.2.1) (fun i => (hint vU vV i).2.2.2.2.2.2)
      c2 c3
    obtain ⟨kU, kV, kJ⟩ := key
    have hV0 : (w'.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      exact (ae_restrict_union_iff (D 0 : Set (EuclideanSpace ℝ (Fin n)))
        (D 1 : Set (EuclideanSpace ℝ (Fin n)))
        (fun x => w'.val.snd.snd x = 0)).mpr ⟨kV 0, kV 1⟩
    have hrig' := section2_piecewise_rigidity n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain w' kU hV0 kJ hΩ0
    constructor
    · filter_upwards [hrig'.1, hw1] with x hx hx1
      have h0 : max (u.val.fst.fst x - m) 0 = 0 := by rw [← hx1]; exact hx
      exact sub_nonpos.mp ((le_max_left _ _).trans_eq h0)
    · filter_upwards [hrig'.2, hw4] with x hx hx1
      have h0 : max (u.val.snd.fst x - m) 0 = 0 := by rw [← hx1]; exact hx
      exact sub_nonpos.mp ((le_max_left _ _).trans_eq h0)

end PaperFormalization.Internal

end
