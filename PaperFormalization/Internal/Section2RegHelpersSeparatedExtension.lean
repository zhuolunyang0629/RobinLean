module

public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import PaperFormalization.Internal.Section2RegHelpersSeparatedExtensionWeak
public import PaperFormalization.Internal.TraceLocality
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import PaperFormalization.Internal.Section2PhaseBoundaryLemmas

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "E" => section2_a32_space
local notation "O" => section2_a32_opens
local notation "sigma" => section2_a32_surface

/-- A separated Lipschitz inclusion component admits a contractive H¹ zero extension. -/
theorem section2_separated_h1_extension : ∀
    (n : ℕ) (hn : 2 ≤ n) (D : Fin 2 → O n)
    (hb : ∀ i, Bornology.IsBounded (D i : Set (E n)))
    (hL : ∀ i, Geometry.has_lipschitz_boundary (D i)),
  (∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (E n)), ∀ y ∈ (D 1 : Set (E n)),
    η ≤ dist x y) →
  ∃ (hVb : Bornology.IsBounded ((D 0 ⊔ D 1 : O n) : Set (E n)))
    (hVL : Geometry.has_lipschitz_boundary (D 0 ⊔ D 1)),
  ∀ i : Fin 2, ∃ Z : ↥(h1_subspace (D i)) →L[ℝ]
      ↥(h1_subspace (D 0 ⊔ D 1)),
    ‖Z‖ ≤ 1 ∧ ∀ w : ↥(h1_subspace (D i)),
      ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D i : Set (E n))] w.val.fst ∧
      ((Z w).val.snd : E n → E n) =ᵐ[volume.restrict (D i : Set (E n))] w.val.snd ∧
      (boundary_trace n hn (D 0 ⊔ D 1) hVb hVL (Z w) : E n → ℝ)
        =ᵐ[sigma (D i)] (boundary_trace n hn (D i) (hb i) (hL i) w : E n → ℝ) ∧
      (∀ j : Fin 2, j ≠ i →
        ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D j : Set (E n))] (fun _ => 0) ∧
        ((Z w).val.snd : E n → E n) =ᵐ[volume.restrict (D j : Set (E n))] (fun _ => 0) ∧
        (boundary_trace n hn (D 0 ⊔ D 1) hVb hVL (Z w) : E n → ℝ)
          =ᵐ[sigma (D j)] (fun _ => 0)) := by
  intro n hn D hb hL hgap
  let V : O n := D 0 ⊔ D 1
  have hVb : Bornology.IsBounded (V : Set (E n)) := by
    change Bornology.IsBounded ((D 0 : Set (E n)) ∪ D 1)
    exact (hb 0).union (hb 1)
  have hclDisj : Disjoint (closure (D 0 : Set (E n)))
      (closure (D 1 : Set (E n))) := phase_closure_inclusions_disjoint_helper D hgap
  have hDiV (i : Fin 2) : D i ≤ V := by
    intro x hx
    fin_cases i
    · change x ∈ (D 0 : Set (E n)) ∪ D 1
      exact Or.inl hx
    · change x ∈ (D 0 : Set (E n)) ∪ D 1
      exact Or.inr hx
  have hfront (i : Fin 2) : frontier (D i : Set (E n)) ⊆ frontier (V : Set (E n)) := by
    intro x hx
    have hxcl : x ∈ closure (D i : Set (E n)) := frontier_subset_closure hx
    have hxnot : x ∉ (V : Set (E n)) := by
      intro hxV
      rcases hxV with hx0 | hx1
      · fin_cases i
        · have hxD : x ∈ frontier (D 0 : Set (E n)) := by simpa using hx
          rw [(D 0).isOpen.frontier_eq] at hxD
          exact hxD.2 hx0
        · have hxcl1 : x ∈ closure (D 1 : Set (E n)) := by simpa using hxcl
          exact Set.disjoint_left.mp hclDisj.symm hxcl1 (subset_closure hx0)
      · fin_cases i
        · have hxcl0 : x ∈ closure (D 0 : Set (E n)) := by simpa using hxcl
          exact Set.disjoint_left.mp hclDisj hxcl0 (subset_closure hx1)
        · have hxD : x ∈ frontier (D 1 : Set (E n)) := by simpa using hx
          rw [(D 1).isOpen.frontier_eq] at hxD
          exact hxD.2 hx1
    rw [V.isOpen.frontier_eq]
    exact ⟨closure_mono (hDiV i) hxcl, hxnot⟩
  have hVL : Geometry.has_lipschitz_boundary V := by
    have hfrontdisj : Disjoint (frontier (D 0 : Set (E n)))
        (frontier (D 1 : Set (E n))) := by
      rw [Set.disjoint_left]
      intro x hx0 hx1
      exact Set.disjoint_left.mp hclDisj
        (frontier_subset_closure hx0) (frontier_subset_closure hx1)
    apply phase_boundary_union (D 0) (D 1) (hL 0) (hL 1)
    exact hfrontdisj
  refine ⟨hVb, hVL, ?_⟩
  intro i
  refine (section2_h1_zero_extend_one hn D i (hb i) (hL i) hgap).elim ?_
  intro Z hZ
  have hZnorm := hZ.1
  have hZall := hZ.2
  have hZscalar (w : ↥(h1_subspace (D i))) := (hZall w).1
  have hZgrad (w : ↥(h1_subspace (D i))) := (hZall w).2.1
  have hZother (w : ↥(h1_subspace (D i))) := (hZall w).2.2
  refine ⟨Z, hZnorm, ?_⟩
  intro w
  have hinter (j : Fin 2) :
      frontier (D j : Set (E n)) ∩ frontier (V : Set (E n)) =
        frontier (D j : Set (E n)) := Set.inter_eq_left.mpr (hfront j)
  have htraceI := boundary_trace_ae_eq_of_le hn (hDiV i) (hb i) (hL i)
    hVb hVL (Z w) w (hZscalar w).symm
  have htraceI' :
      (boundary_trace n hn V hVb hVL (Z w) : E n → ℝ) =ᵐ[sigma (D i)]
        (boundary_trace n hn (D i) (hb i) (hL i) w : E n → ℝ) := by
    simpa only [section2_a32_surface, hinter i] using htraceI.symm
  refine ⟨hZscalar w, hZgrad w, htraceI', ?_⟩
  intro j hji
  have hzeroPair :
      ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D j : Set (E n))] (fun _ => 0) ∧
      ((Z w).val.snd : E n → E n) =ᵐ[volume.restrict (D j : Set (E n))] (fun _ => 0) :=
    hZother w j hji
  rcases hzeroPair with ⟨hzeroF, hzeroG⟩
  have hzeroF' :
      ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D j : Set (E n))]
        (((0 : ↥(h1_subspace (D j))).val.fst : E n → ℝ)) := by
    change ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D j : Set (E n))]
      ((0 : Lp ℝ 2 (volume.restrict (D j : Set (E n)))) : E n → ℝ)
    exact hzeroF.trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (D j : Set (E n)))).symm
  have htraceJ := boundary_trace_ae_eq_of_le hn (hDiV j) (hb j) (hL j)
    hVb hVL (Z w) (0 : ↥(h1_subspace (D j))) hzeroF'.symm
  have htraceJ' :
      (boundary_trace n hn V hVb hVL (Z w) : E n → ℝ) =ᵐ[sigma (D j)]
        (fun _ => 0) := by
    change (boundary_trace n hn V hVb hVL (Z w) : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (D j : Set (E n)))] (0 : E n → ℝ)
    calc
      (boundary_trace n hn V hVb hVL (Z w) : E n → ℝ) =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
            (frontier (D j : Set (E n)))]
          (boundary_trace n hn (D j) (hb j) (hL j)
            (0 : ↥(h1_subspace (D j))) : E n → ℝ) := by
        simpa only [hinter j] using htraceJ.symm
      _ =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
            (frontier (D j : Set (E n)))] (0 : E n → ℝ) := by
        simpa only [map_zero] using
          (Lp.coeFn_zero ℝ 2
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
              (frontier (D j : Set (E n)))))
  exact ⟨hzeroF, hzeroG, htraceJ'⟩

end PaperFormalization.Internal

end
