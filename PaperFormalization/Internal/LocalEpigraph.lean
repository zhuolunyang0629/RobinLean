module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Frontiers of local strict epigraphs

A continuous strict epigraph has its graph as frontier. Restriction to an open
horizontal set and localization in an open cylinder give the same criterion
for a set whose strict-epigraph description is only local.
-/

set_option autoImplicit false

public section

open Set

namespace PaperFormalization.Internal

/-- The frontier of the strict epigraph of a continuous real function is its graph. -/
theorem mem_frontier_strict_epigraph_iff
    {X : Type*} [TopologicalSpace X] {φ : X → ℝ} (hφ : Continuous φ)
    {y : X} {t : ℝ} :
    (y, t) ∈ frontier {p : X × ℝ | φ p.1 < p.2} ↔ φ y = t := by
  have hfst : Continuous (fun p : X × ℝ => φ p.1) := hφ.comp continuous_fst
  constructor
  · intro hp
    exact frontier_lt_subset_eq hfst continuous_snd hp
  · intro h
    rw [(isOpen_lt hfst continuous_snd).frontier_eq]
    refine ⟨?_, ?_⟩
    · have ht : t ∈ closure (Ioi (φ y)) := by
        rw [closure_Ioi]
        exact h.le
      have himage : (fun s : ℝ => (y, s)) '' Ioi (φ y) ⊆
          {p : X × ℝ | φ p.1 < p.2} := by
        rintro p ⟨s, hs, rfl⟩
        exact hs
      exact closure_mono himage
        (mem_closure_image (continuous_const.prodMk continuous_id).continuousAt ht)
    · exact not_lt.mpr h.ge

/-- Inside an open cylinder, a local strict-epigraph description with a continuous
local graph identifies the frontier, without conditions on the set outside the cylinder. -/
theorem mem_frontier_iff_eq_of_local_strict_epigraph
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {φ : X → ℝ} (hφ : ContinuousOn φ U) {V : Set (X × ℝ)} {r : ℝ}
    (hV : ∀ y ∈ U, ∀ t : ℝ, |t| < r → ((y, t) ∈ V ↔ φ y < t))
    {y : X} (hy : y ∈ U) {t : ℝ} (ht : |t| < r) :
    (y, t) ∈ frontier V ↔ φ y = t := by
  let j : U × ℝ → X × ℝ := Prod.map Subtype.val id
  let E : Set (U × ℝ) := {p | φ p.1 < p.2}
  let C : Set (U × ℝ) := univ ×ˢ Ioo (-r) r
  have hj : Continuous j := continuous_subtype_val.prodMap continuous_id
  have hjOpen : IsOpenMap j := hU.isOpenMap_subtype_val.prodMap IsOpenMap.id
  have hC : IsOpen C := isOpen_univ.prod isOpen_Ioo
  have hlocal : (j ⁻¹' V) ∩ C = E ∩ C := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, hp.2⟩
      exact (hV p.1 p.1.property p.2 (abs_lt.mpr hp.2.2)).mp hp.1
    · intro hp
      refine ⟨?_, hp.2⟩
      exact (hV p.1 p.1.property p.2 (abs_lt.mpr hp.2.2)).mpr hp.1
  have hfrontier : frontier (j ⁻¹' V) ∩ C = frontier E ∩ C := by
    rw [← frontier_inter_open_inter hC, hlocal, frontier_inter_open_inter hC]
  have hpC : ((⟨y, hy⟩ : U), t) ∈ C := ⟨mem_univ _, abs_lt.mp ht⟩
  have hpreimage : (y, t) ∈ frontier V ↔
      ((⟨y, hy⟩ : U), t) ∈ frontier (j ⁻¹' V) := by
    change ((⟨y, hy⟩ : U), t) ∈ j ⁻¹' frontier V ↔ _
    rw [hjOpen.preimage_frontier_eq_frontier_preimage hj]
  have hlocalFrontier : ((⟨y, hy⟩ : U), t) ∈ frontier (j ⁻¹' V) ↔
      ((⟨y, hy⟩ : U), t) ∈ frontier E := by
    constructor
    · intro hp
      exact ((Set.ext_iff.mp hfrontier _).mp ⟨hp, hpC⟩).1
    · intro hp
      exact ((Set.ext_iff.mp hfrontier _).mpr ⟨hp, hpC⟩).1
  exact hpreimage.trans (hlocalFrontier.trans
    (mem_frontier_strict_epigraph_iff hφ.domRestrict))

end PaperFormalization.Internal

end
