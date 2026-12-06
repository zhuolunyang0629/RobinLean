module

public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section5MainDatumId
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section4C2Graph
public import Mathlib.Topology.Sets.Opens

/-! # Identification of the face datum with the inclusion representative

On the compact face pieces `Γ_ρ = face_i(closedBall 0 ρ)`, `ρ < R₀`, of the placed inclusion `Dᵢ`, the local trace continuity lemma
(`section5_local_trace_continuous`, applied on `D₀ ∪ D₁` with the open set `(closure D_j)ᶜ`, `j ≠ i`) identifies
the trace with `vM`, and the datum hypothesis identifies it with `g i ∘ proj`; `section5_main_datum_eq_of_ae`
turns the resulting a.e. identity into equality on `ball 0 R₀`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology

namespace PaperFormalization.Internal

/-- The face datum equals `vM` on the face, everywhere on `ball 0 R₀`. -/
theorem section5_main_datum_ident_of_trace (n : ℕ) (hn : 2 ≤ n) {R₀ : ℝ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) (ε : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Vminus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hV : Vminus = D 0 ⊔ D 1)
    (hb : Bornology.IsBounded (Vminus : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary Vminus) (um : ↥(Sobolev.h1_subspace Vminus))
    (vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (hcl : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∈
        closure (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hnotin : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∉
        (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : ∀ i j : Fin 2, i ≠ j → ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ closure (D j : Set (EuclideanSpace ℝ (Fin n))))
    (hvM_cont : ∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvu : vM =ᵐ[volume.restrict (Vminus : Set (EuclideanSpace ℝ (Fin n)))]
      (um.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg_cont : ∀ i, ContinuousOn (g i) (Metric.ball 0 R₀))
    (hg_ae : ∀ i, ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i)),
      g i (Q (x - a)).fst = (Section2.boundary_trace n hn Vminus hb hl um : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      g i t = vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) := by
  intro i
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hfin3 : ∀ i j m : Fin 2, i ≠ j → m = i ∨ m = j := by decide
  have hjex : ∃ j : Fin 2, i ≠ j := by
    rcases hfin i with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨j, hij⟩ := hjex
  let Ψ : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hΦcont : ContinuousOn
      (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
      (Metric.ball 0 R₀) :=
    continuousOn_const.add (Ψ.continuous.comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_const.add (h i).2.continuousOn)))
  have hsubV : ∀ m : Fin 2, (D m : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Vminus : Set _) := by
    intro m; rw [hV, TopologicalSpace.Opens.coe_sup]
    rcases hfin m with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hpick : ∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin n)), x ∈ closure (D m : Set _) →
      x ∉ closure (D j : Set (EuclideanSpace ℝ (Fin n))) → x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro m x hx hxj
    rcases hfin3 i j m hij with hm | hm <;> rw [hm] at hx
    · exact hx
    · exact absurd hx hxj
  have hnoD : ∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin n)), x ∈ closure (D i : Set _) →
      x ∉ (D i : Set (EuclideanSpace ℝ (Fin n))) → x ∉ (D m : Set (EuclideanSpace ℝ (Fin n))) := by
    intro m x hxc hxi hxm
    rcases hfin3 i j m hij with hm | hm <;> rw [hm] at hxm
    · exact hxi hxm
    · exact hdisj i j hij x hxc (subset_closure hxm)
  refine section5_main_datum_eq_of_ae Q a (k := fun t => (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)
    (hg_cont i) ((hvM_cont i).comp hΦcont (fun t ht => hcl i t ht)) (fun ρ hρ => ?_)
  have hcb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ ⊆ Metric.ball 0 R₀ :=
    Metric.closedBall_subset_ball hρ
  set Γ := (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ with hΓ
  have hΓc : IsClosed Γ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ).image_of_continuousOn
      (hΦcont.mono hcb)).isClosed
  have hΓfr : Γ ⊆ frontier (Vminus : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Vminus.isOpen.frontier_eq]
    have hc := hcl i t (hcb ht)
    refine ⟨closure_mono (hsubV i) hc, ?_⟩
    rw [hV, TopologicalSpace.Opens.coe_sup]
    rintro (hx | hx)
    · exact hnoD 0 _ hc (hnotin i t (hcb ht)) hx
    · exact hnoD 1 _ hc (hnotin i t (hcb ht)) hx
  have hO : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ Γ ⊆ O ∧
      ContinuousOn vM (closure (Vminus : Set (EuclideanSpace ℝ (Fin n))) ∩ O) := by
    refine ⟨(closure (D j : Set (EuclideanSpace ℝ (Fin n))))ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hdisj i j hij _ (hcl i t (hcb ht))
    · refine (hvM_cont i).mono ?_
      rintro x ⟨hx1, hx2⟩
      rw [hV, TopologicalSpace.Opens.coe_sup, closure_union] at hx1
      rcases hx1 with hx1 | hx1
      · exact hpick 0 x hx1 hx2
      · exact hpick 1 x hx1 hx2
  have hT1 := section5_local_trace_continuous n hn Vminus hb hl Γ um vM hΓc hΓfr hO hvu
  have hΓsub : Γ ⊆ Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : ‖t‖ < R₀ := lt_of_le_of_lt (by simpa using ht) hρ
    simp [Section3.section3Graph, ht']
  have hg' := ae_restrict_of_ae_restrict_of_subset hΓsub (hg_ae i)
  filter_upwards [hg', hT1] with x h1 h2
  rw [h1, h2]

end PaperFormalization.Internal

end
