module

public import PaperFormalization.Internal.Section7LinearPosVanish
public import PaperFormalization.Internal.Section7LinearPhasePsi
public import PaperFormalization.Internal.Section7LinearSolutionRefl
public import PaperFormalization.Internal.Section2MaximumPrincipleEnergy
public import PaperFormalization.Internal.Section2PhaseFacts
public import PaperFormalization.Internal.Section7LinearUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 7, Lemma 7.3: the comparison argument

For the comparison function `v`, a Robin solution `u` with datum `x_j` on `∂Ω`, `w = v - u` and the test function
`ψ = (1_{x_j > 0} w)⁺` (zero outer trace because `Tr w₊ = x_j - x_j = 0` on `∂Ω`), the weak form of `u` and the
Green identities for `v` give `E₂(w, ψ) ≤ 0` and `E₃(w, ψ) ≤ 0`; `section2_energy_vanishing` and
`section2_piecewise_rigidity` then give `ψ = 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The comparison argument in a general reflection-invariant configuration. -/
theorem section7_linear_pos_core (n : ℕ) (hn : 2 ≤ n)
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
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : 1 ≤ γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n)
    (b : Fin 2 → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1)
    (hkb : ∀ i, k i * b i = γ⁻¹ * (1 - b i))
    (hΩR : ∀ x, gt836ReflectionIsometry j x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (Ω : Set
        (EuclideanSpace ℝ (Fin n))))
    (hDR : ∀ i x, gt836ReflectionIsometry j x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (D i :
        Set (EuclideanSpace ℝ (Fin n))))
    (hnullU : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (frontier ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩ {x |
        x j = 0}) = 0)
    (hnullV : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (frontier ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))) ∩ {x | x j = 0}) = 0)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hφ : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] fun x
        => x j)
    (u v : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hu : Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (hoddU : ∀ᵐ x ∂volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        u.val.fst.fst (gt836ReflectionIsometry j x) = -u.val.fst.fst x)
    (hoddV : ∀ᵐ x ∂volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        : Set (EuclideanSpace ℝ (Fin n))), u.val.snd.fst (gt836ReflectionIsometry j x) =
        -u.val.snd.fst x)
    (hv1 : (v.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n)))] fun x => 1 * x j)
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
        (EuclideanSpace ℝ (Fin n))))] fun x => 1 * x j)
    (hv4 : ∀ᵐ x ∂volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))), v.val.snd.fst (gt836ReflectionIsometry j x) =
        -v.val.snd.fst x)
    (hv5 : ∀ i, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))), v.val.snd.fst x = b i
        * x j)
    (hv6 : ∀ i, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))), v.val.snd.snd x = b i
        • EuclideanSpace.single j (1 : ℝ))
    (hv7 : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))),
        (Section2.boundary_trace n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).2.2 ⟨v.val.snd, v.property.2⟩ :
        EuclideanSpace ℝ (Fin n) → ℝ) x = b i * x j)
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
              (EuclideanSpace ℝ (Fin n)))))
    (hG2 : ∀ (f : ↥(Sobolev.h1_subspace (D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))))) (i : Fin 2),
      ∫ x in (D i : Set (EuclideanSpace ℝ (Fin n))), (f.val.snd x) j = ∫ x, (Section2.boundary_trace
          n hn (D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
          (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
          hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
          hclearance hgap).2.2 f : EuclideanSpace ℝ (Fin n) → ℝ) x * x j
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) :
    (∀ᵐ x ∂volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))), 0 < x
        j → x j ≤ u.val.fst.fst x) ∧
      (∀ i, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < x j → b i * x j ≤
          u.val.snd.fst x) := by
  have gg := (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap)
  have hUR := section7_linear_refl_mem_sdiff j _ (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
      hΩR hDR
  have hVR := section7_linear_refl_sup j D hDR
  have hUm : MeasurableSet ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
      (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := (Ω.isOpen.sdiff
      isClosed_closure).measurableSet
  have hwf : ((v - u).val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((⟨(Ω : Set
      (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
      (EuclideanSpace ℝ (Fin n)))] fun x => v.val.fst.fst x - u.val.fst.fst x :=
    Lp.coeFn_sub _ _
  have hwmf : ((v - u).val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((D 0 ⊔ D 1 :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))] fun x =>
      v.val.snd.fst x - u.val.snd.fst x :=
    Lp.coeFn_sub _ _
  have hvodd : ∀ᵐ x ∂volume.restrict ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
      (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))), v.val.fst.fst
      (gt836ReflectionIsometry j x) = -v.val.fst.fst x :=
    section7_linear_odd_of_eq j hUm hUR hv1 fun x _ => by
      simp only [gt836ReflectionIsometry_apply, ite_true]
      ring
  have hwoddU := section7_linear_odd_sub j hUm hUR hwf hvodd hoddU
  have hwoddV := section7_linear_odd_sub j (D 0 ⊔ D 1).isOpen.measurableSet hVR hwmf hv4 hoddV
  have hpU := section7_linear_phase_psi hn j gg.1.1 gg.1.2 hUR hnullU ⟨(v - u).val.fst, (v -
      u).property.1⟩
    hwoddU
  have hpV := section7_linear_phase_psi hn j gg.2.1 gg.2.2 hVR hnullV ⟨(v - u).val.snd, (v -
      u).property.2⟩
    hwoddV
  let ψ : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) :=
    ⟨WithLp.toLp 2 (hpU.choose.val, hpV.choose.val), ⟨hpU.choose.property, hpV.choose.property⟩⟩
  have hw3 := section7_linear_clm_sub_ae (Section2.boundary_trace n hn _ gg.1.1 gg.1.2)
    (⟨v.val.fst, v.property.1⟩ : ↥(Sobolev.h1_subspace (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))))) ⟨u.val.fst, u.property.1⟩
  have hw4 := section7_linear_clm_sub_ae (Section2.boundary_trace n hn _ gg.2.1 gg.2.2)
    (⟨v.val.snd, v.property.2⟩ : ↥(Sobolev.h1_subspace (D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))))) ⟨u.val.snd, u.property.2⟩
  have hΩ0 := section7_linear_pos_outer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ k hk j φ u v (v - u) ψ hu hφ hv3 hw3 hpU.choose_spec.2.2
  have c2 := section7_linear_pos_ext_energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ k hk j φ u v (v - u) ψ hu hγ1 b hb0 hb1 hv2 hv3 hv7 (Lp.coeFn_sub _ _)
    hw3 hw4 hpU.choose_spec.2.2 hΩ0 hG1
  have c3 := section7_linear_pos_int_energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ k hk j φ u v (v - u) ψ hu b hkb hv3 hv6 hv7 (Lp.coeFn_sub _ _)
    hw3 hw4 hG2
  have hvan := section7_linear_pos_vanish n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap hΩc hDc γ hγ k hk j (v - u) ψ hpU.choose_spec.2.1 hpV.choose_spec.2.1
        hpU.choose_spec.2.2
    hpV.choose_spec.2.2 hΩ0 c2 c3
  have hfU : (hpU.choose.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((⟨(Ω : Set
      (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
      (EuclideanSpace ℝ (Fin n)))] 0 := hvan.1
  have hfV : (hpV.choose.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ((D 0 ⊔ D 1 :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
      hvan.2
  have kU := section7_linear_le_of_pos_zero j hpU.choose_spec.1 hfU
  have kV := section7_linear_le_of_pos_zero j hpV.choose_spec.1 hfV
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [kU, hwf, hv1] with x h1 h2 h3 hx
    have := h1 hx
    change ((v - u).val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ 0 at this
    rw [h2, h3] at this
    linarith
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (section7_linear_sub_sup D i) kV,
      ae_restrict_of_ae_restrict_of_subset (section7_linear_sub_sup D i) hwmf, hv5 i] with x h1 h2
          h3 hx
    have := h1 hx
    change ((v - u).val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ 0 at this
    rw [h2, h3] at this
    linarith

end PaperFormalization.Internal

end
