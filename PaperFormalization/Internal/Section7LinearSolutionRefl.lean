module

public import PaperFormalization.Internal.Section7LinearSolutionReflElem
public import PaperFormalization.Internal.Section2PhaseFacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Section 7, Lemma 7.3: the reflected Robin solution

`w = s · u ∘ R` in both phases (built from the composition maps of `Section7LinearTraceRefl`); its traces are
`s · (Tr u) ∘ R`; the three clauses of `Section2.is_robin_solution` for `w` follow from those of `u`
tested with `v ∘ R` (`Section7LinearSolutionReflAux`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Section2

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The reflected function is a Robin solution, given its phase facts. -/
theorem section7_linear_refl_robin (n : ℕ) (hn : 2 ≤ n)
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
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n) (s : ℝ) (hss : s * s = 1)
    (hΩR : ∀ x, gt836ReflectionIsometry j x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hDR : ∀ i x, gt836ReflectionIsometry j x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))))
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ∀ x, g (gt836ReflectionIsometry j x) = s * g x)
    (hφ : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
          g)
    (u w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hu : Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (hTwp : (boundary_trace n hn _ (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz
        hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
            hD_lipschitz
        hD_inside hclearance hgap).1.2 ⟨w.val.fst, w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
            (EuclideanSpace ℝ (Fin n))) ∪ D 1)))]
      fun x => s * (boundary_trace n hn _ (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
          hD_lipschitz
        hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
            hD_lipschitz
        hD_inside hclearance hgap).1.2 ⟨u.val.fst, u.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
          (gt836ReflectionIsometry j x))
    (hTwm : (boundary_trace n hn _ (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz
        hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
            hD_lipschitz
        hD_inside hclearance hgap).2.2 ⟨w.val.snd, w.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
            (EuclideanSpace ℝ (Fin n))))]
      fun x => s * (boundary_trace n hn _ (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
          hD_lipschitz
        hD_inside hclearance hgap).2.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
            hD_lipschitz
        hD_inside hclearance hgap).2.2 ⟨u.val.snd, u.property.2⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
          (gt836ReflectionIsometry j x))
    (hwps : (w.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
          (EuclideanSpace ℝ (Fin n))) ∪ D 1))]
      fun x => s • (gt836ReflectionIsometry j).symm (u.val.fst.snd (gt836ReflectionIsometry j x)))
    (hwms : (w.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
          (EuclideanSpace ℝ (Fin n)))]
      fun x => s • (gt836ReflectionIsometry j).symm (u.val.snd.snd (gt836ReflectionIsometry j x))) :
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ w := by
  have hu1 := hu.1
  have hu2 := hu.2.1
  have hu3 := hu.2.2
  have gg := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap
  have hUR := section7_linear_refl_mem_sdiff j _ (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
      hΩR hDR
  have hVR := section7_linear_refl_sup j D hDR
  have hμU := section7_linear_refl_measurePreserving j
    (Ω.isOpen.sdiff (isClosed_closure (s := (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D
        1))).measurableSet hUR
  have hμD : ∀ i, MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) (volume.restrict (D i : Set
          (EuclideanSpace ℝ (Fin n)))) := fun i =>
    section7_linear_refl_measurePreserving j (D i).isOpen.measurableSet (hDR i)
  have hσΩ := section7_linear_refl_hausdorff_mp j (n - 1) hΩR
  have hσD := fun i => section7_linear_refl_hausdorff_mp j (n - 1) (hDR i)
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hjump := fun i => section7_linear_refl_jump_ae (((htrans _ _).1 hTwp).2 i) ((htrans _ _).2
      hTwm i)
  refine ⟨?_, ?_, ?_⟩
  · exact section7_linear_refl_datum j hσΩ hss hg ((htrans _ _).1 hTwp).1 hu1 hφ
  · intro v hv0
    have hT := section7_linear_refl_tests hn j gg.1.1 gg.1.2 hUR v
    have hTv' := hT.choose_spec.1
    have hv's := hT.choose_spec.2
    exact section7_linear_refl_clause_ext j _ _ hμU hσD γ s _ _ _ _ _ _ _ _ _ _
      (hu2 hT.choose ((((htrans _ _).1 hTv').1).trans (hσΩ.quasiMeasurePreserving.ae_eq_comp hv0)))
      hwps hv's hjump (fun i => ((htrans _ _).1 hTv').2 i)
  · intro z
    have hT := section7_linear_refl_tests hn j gg.2.1 gg.2.2 hVR z
    have hTz' := hT.choose_spec.1
    have hz's := hT.choose_spec.2
    exact section7_linear_refl_clause_int j _ _ hμD hσD γ s k _ _ _ _ _ _ _ _ _ _ (hu3 hT.choose)
      (fun i => ae_restrict_of_ae_restrict_of_subset (section7_linear_sub_sup D i) hwms)
      (fun i => ae_restrict_of_ae_restrict_of_subset (section7_linear_sub_sup D i) hz's) hjump
      (fun i => (htrans _ _).2 hTz' i)

/-- The reflected function `s · u ∘ R` is again a Robin solution with the same datum. -/
theorem section7_linear_solution_reflection : section7_linear_solution_reflection_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk j s hs
    hΩR hDR Uset Vset SΩ φ g hg hφ u hu
  have gg := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap
  have hUR := section7_linear_refl_mem_sdiff j _ (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
      hΩR hDR
  have hVR := section7_linear_refl_sup j D hDR
  have hEU := section7_linear_refl_element hn j gg.1.1 gg.1.2 hUR s ⟨u.val.fst, u.property.1⟩
  have hEV := section7_linear_refl_element hn j gg.2.1 gg.2.2 hVR s ⟨u.val.snd, u.property.2⟩
  have hW := section7_linear_piecewise_mk hEU.choose hEV.choose
  have hwf := hW.choose_spec.1
  have hws := hW.choose_spec.2
  have hwU : (⟨hW.choose.val.fst, hW.choose.property.1⟩ : ↥(h1_subspace _)) = hEU.choose :=
    Subtype.ext hwf
  have hwV : (⟨hW.choose.val.snd, hW.choose.property.2⟩ : ↥(h1_subspace _)) = hEV.choose :=
    Subtype.ext hws
  have hTwp := (Filter.EventuallyEq.of_eq (congrArg (fun z =>
      ((boundary_trace n hn _ gg.1.1 gg.1.2 z : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ))
          hwU)).trans
    hEU.choose_spec.1
  have hTwm := (Filter.EventuallyEq.of_eq (congrArg (fun z =>
      ((boundary_trace n hn _ gg.2.1 gg.2.2 z : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ))
          hwV)).trans
    hEV.choose_spec.1
  have hwpf := (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 _ => (z :
      EuclideanSpace ℝ (Fin n) → ℝ))
    (congrArg (fun p => p.fst) hwf))).trans hEU.choose_spec.2.1
  have hwps := (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp (EuclideanSpace ℝ (Fin n)) 2 _ =>
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (congrArg (fun p => p.snd) hwf))).trans hEU.choose_spec.2.2
  have hwmf := (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 _ => (z :
      EuclideanSpace ℝ (Fin n) → ℝ))
    (congrArg (fun p => p.fst) hws))).trans hEV.choose_spec.2.1
  have hwms := (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp (EuclideanSpace ℝ (Fin n)) 2 _ =>
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (congrArg (fun p => p.snd) hws))).trans hEV.choose_spec.2.2
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  exact ⟨hW.choose, section7_linear_refl_robin n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside
    hclearance hgap γ hγ k hk j s hss hΩR hDR φ g hg hφ u hW.choose hu hTwp hTwm hwps hwms,
    hwpf, section7_linear_symm_ae j hwps, hwmf, section7_linear_symm_ae j hwms⟩

end PaperFormalization.Internal

end
