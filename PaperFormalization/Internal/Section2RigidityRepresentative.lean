module

public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.LipschitzComponents
public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.WeakGradientZeroConstant
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.WeakGradientBasic

/-! # Smooth representatives and traces for zero weak gradients -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Smooth interpolation on a finite family of disjoint compact sets. -/
theorem exists_contDiff_compact_eqOn_of_disjoint_compacts
    {n : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Set (EuclideanSpace ℝ (Fin n))) (hK : ∀ i, IsCompact (K i))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j))) (c : ι → ℝ) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ i, EqOn F (fun _ => c i) (K i) := by
  classical
  let O (i : ι) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(⋃ j : {j : ι // j ≠ i}, K j.val)ᶜ,
      (isClosed_iUnion_of_finite fun j : {j : ι // j ≠ i} => (hK j.val).isClosed).isOpen_compl⟩
  have hKO (i : ι) : K i ⊆ (O i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx hother
    obtain ⟨j, hj⟩ := mem_iUnion.mp hother
    exact Set.disjoint_left.mp (hdis (Ne.symm j.property)) hx hj
  have hcut (i : ι) := exists_contDiff_compact_cutoff_of_isCompact (hK i) (hKO i)
  choose χ hχsmooth hχcompact hχsupp hχone hχrange hχgrad using hcut
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i, c i • χ i x
  refine ⟨F, ContDiff.sum (fun i _ => ContDiff.const_smul (c i) (hχsmooth i)), ?_, ?_⟩
  · have hcompact : HasCompactSupport (∑ i, fun x => c i • χ i x) :=
      HasCompactSupport.finset_sum (fun i _ => (hχcompact i).smul_left (f := fun _ => c i))
    have hsum : (∑ i, fun x => c i • χ i x) = F := by
      funext x
      exact Finset.sum_apply x _ _
    exact hsum ▸ hcompact
  · intro i x hx
    change (∑ j, c j • χ j x) = c i
    have hone : χ i x = 1 :=
      (hχone i |>.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    rw [Finset.sum_eq_single i]
    · simp only [hone, smul_eq_mul, mul_one]
    · intro j _ hji
      have hz : χ j x = 0 := by
        apply Function.notMem_support.mp
        intro hxs
        have hxo := hχsupp j (subset_tsupport _ hxs)
        exact hxo (mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, hx⟩)
      simp only [hz, smul_zero]
    · simp

/-- A zero weak gradient on a bounded Lipschitz open set has an ambient smooth,
compactly supported representative, with finite image on the domain closure. -/
theorem exists_contDiff_compact_representative_of_weak_gradient_zero
    {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_lipschitz : Geometry.has_lipschitz_boundary W)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : Sobolev.has_weak_gradient_on W w (fun _ => 0)) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      w =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] F ∧
      (F '' closure (W : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (Set E) := {C | ∃ x ∈ (W : Set E), C = connectedComponentIn (W : Set E) x}
  have hcomponents := finite_components_and_disjoint_closures_of_has_lipschitz_boundary
    hW_bounded hW_lipschitz
  have hS : S.Finite := hcomponents.1
  let : Fintype S := hS.fintype
  have hCopen (C : S) : IsOpen (C.val) := by
    rcases C.property with ⟨x, hx, hC⟩
    rw [hC]
    exact W.isOpen.connectedComponentIn
  have hCsub (C : S) : C.val ⊆ (W : Set E) := by
    rcases C.property with ⟨x, hx, hC⟩
    rw [hC]
    exact connectedComponentIn_subset _ _
  have hCconn (C : S) : IsConnected C.val := by
    rcases C.property with ⟨x, hx, hC⟩
    rw [hC]
    exact isConnected_connectedComponentIn_iff.mpr hx
  have hCconstant (C : S) : ∃ c : ℝ, w =ᵐ[volume.restrict C.val] fun _ => c := by
    let O : TopologicalSpace.Opens E := ⟨C.val, hCopen C⟩
    exact exists_ae_eq_const_of_has_weak_gradient_on_zero (Ω := O) (hCconn C)
      (has_weak_gradient_on_mono hw (hCsub C))
  choose c hc using hCconstant
  have hK (C : S) : IsCompact (closure C.val) :=
    (hW_bounded.subset (hCsub C)).isCompact_closure
  have hdis : Pairwise (fun C B : S => Disjoint (closure C.val) (closure B.val)) := by
    intro C B hne
    rcases C.property with ⟨x, hx, hCx⟩
    rcases B.property with ⟨y, hy, hBy⟩
    rw [hCx, hBy]
    apply hcomponents.2 x hx y hy
    intro hxy
    exact hne (Subtype.ext (hCx.trans (hxy.trans hBy.symm)))
  obtain ⟨F, hFsmooth, hFcompact, hFconst⟩ :=
    exists_contDiff_compact_eqOn_of_disjoint_compacts (fun C : S => closure C.val) hK hdis c
  have hAE (C : S) : ∀ᵐ x ∂volume, x ∈ C.val → w x = c C :=
    ae_imp_of_ae_restrict (hc C)
  have hrep : w =ᵐ[volume.restrict (W : Set E)] F := by
    have hall : ∀ᵐ x ∂volume, ∀ C : S, x ∈ C.val → w x = c C := ae_all_iff.mpr hAE
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
    let C : S := ⟨connectedComponentIn (W : Set E) x, ⟨x, hxW, rfl⟩⟩
    have hxC : x ∈ C.val := mem_connectedComponentIn hxW
    exact (hx C hxC).trans (hFconst C (subset_closure hxC)).symm
  have hfinite : (F '' (W : Set E)).Finite := by
    apply (Set.finite_range c).subset
    rintro y ⟨x, hxW, rfl⟩
    let C : S := ⟨connectedComponentIn (W : Set E) x, ⟨x, hxW, rfl⟩⟩
    exact ⟨C, (hFconst C (subset_closure (mem_connectedComponentIn hxW))).symm⟩
  refine ⟨F, hFsmooth, hFcompact, hrep, hfinite.subset ?_⟩
  intro y hy
  have himage : F '' closure (W : Set E) ⊆ closure (F '' (W : Set E)) :=
    image_closure_subset_closure_image hFsmooth.continuous
  simpa only [hfinite.isClosed.closure_eq] using himage hy

/-- A zero-gradient H¹ element has a smooth compact representative, constant on
component closures; the same representative gives its boundary trace. -/
theorem exists_smooth_trace_representative_of_gradient_zero
    (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_lipschitz : Geometry.has_lipschitz_boundary W)
    (w : ↥(Sobolev.h1_subspace W))
    (hw : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] 0) :
    let σ := (Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set _))
    let T := Section2.boundary_trace n hn W hW_bounded hW_lipschitz
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set _)] F ∧
      (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] F ∧
      (F '' closure (W : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
  intro σ T
  have hweak : Sobolev.has_weak_gradient_on W w.val.fst (fun _ => 0) :=
    (has_weak_gradient_on_congr_ae (Filter.EventuallyEq.rfl) hw).mp w.property
  exact (exists_contDiff_compact_representative_of_weak_gradient_zero
    hW_bounded hW_lipschitz hweak).elim fun F hF =>
      ⟨F, hF.1, hF.2.1, hF.2.2.1,
        ((Section2.boundary_trace_characterization n hn W hW_bounded hW_lipschitz T).mpr rfl)
          F hF.1 hF.2.1 w hF.2.2.1, hF.2.2.2⟩

end PaperFormalization.Internal

end
