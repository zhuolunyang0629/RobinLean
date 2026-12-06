module

public import PaperFormalization.Internal.GT836TraceChart
public import PaperFormalization.Internal.GT836HalfBallTrace
public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Internal.GT836DirichletPullback
public import PaperFormalization.Internal.TraceContDiffOne

/-! # Outer Dirichlet estimate, Step 1: zero trace of `U − Ê` on the flat portion

`zeroOnFlat j H u` is the zero-trace clause of `GT836V11.gt_core` on `T* = B(0,2) ∩ {z_j = 0}`
(verbatim body). With a `C¹` chart `Ψ` (Lipschitz left inverse) mapping the half ball into `W` and
`T*` into `∂W`, the trace of the pullback is the pulled-back trace, the datum identity
`Tr u = F` transports to `T*`, the trace of a `C¹` realization is its restriction, and the zero-trace transfer turns
`Tr (U − Eh) = 0` on `T*` into `zeroOnFlat`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

open PaperFormalization.Sobolev

/-- The zero-trace clause of `gt_core` on the flat portion `T* = B(0,2) ∩ {z_j = 0}` (verbatim body). -/
def zeroOnFlat {n : ℕ} (j : Fin n) (H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let μ := MeasureTheory.volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))
  ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      PaperFormalization.Sobolev.has_weak_gradient_on H (fun x => max (ε * u x) 0) h ∧
      MeasureTheory.MemLp (fun x => max (ε * u x) 0) 2 μ ∧ MeasureTheory.MemLp h 2 μ ∧
      ∃ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
        (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        (∀ k : ℕ,
          ContinuousOn (v k) (closure (H : Set (EuclideanSpace ℝ (Fin n)))) ∧
          ContinuousOn (G k) (closure (H : Set (EuclideanSpace ℝ (Fin n)))) ∧
          (∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))), HasFDerivAt (v k) (innerSL ℝ (G k x)) x) ∧
          IsCompact (closure {x : EuclideanSpace ℝ (Fin n) |
            x ∈ closure (H : Set (EuclideanSpace ℝ (Fin n))) ∧ v k x ≠ 0}) ∧
          Disjoint (closure {x : EuclideanSpace ℝ (Fin n) |
            x ∈ closure (H : Set (EuclideanSpace ℝ (Fin n))) ∧ v k x ≠ 0})
            {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | x j = 0} ∧
          PaperFormalization.Sobolev.has_weak_gradient_on H (v k) (G k) ∧
          MeasureTheory.MemLp (v k) 2 μ ∧ MeasureTheory.MemLp (G k) 2 μ) ∧
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => v k x - max (ε * u x) 0) 2 μ)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => G k x - h x) 2 μ)
          Filter.atTop (nhds 0)

/-- The flat portion `T*` lies in the boundary of the half ball. -/
theorem flat_subset_frontier {n : ℕ} (j : Fin n) :
    {x ∈ Metric.ball (0 : E n) 2 | x j = 0} ⊆
      frontier {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} := by
  intro x hx
  have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx.1
  have hcj : Continuous fun z : E n => z j := PiLp.continuous_apply 2 _ j
  have hopen : IsOpen {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)
  refine ⟨?_, by rw [hopen.interior_eq]; exact fun h => lt_irrefl (0 : ℝ) (hx.2 ▸ h.2)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := min (ε / 2) ((2 - ‖x‖) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 := min_le_left (ε / 2) ((2 - ‖x‖) / 2)
  have hδ2 := min_le_right (ε / 2) ((2 - ‖x‖) / 2)
  have he : ‖(EuclideanSpace.single j δ : E n)‖ = δ := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hδ0.le]
  refine ⟨x + EuclideanSpace.single j δ, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    calc ‖x + EuclideanSpace.single j δ‖ ≤ ‖x‖ + ‖(EuclideanSpace.single j δ : E n)‖ :=
          norm_add_le _ _
      _ < 2 := by rw [he]; linarith
  · simp only [PiLp.add_apply, PiLp.single_apply, ite_true, hx.2, zero_add]
    exact hδ0
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, he]
    linarith

/-- The closure of the half ball lies in `B(0, 3)`. -/
theorem closure_halfBall_subset {n : ℕ} (j : Fin n) :
    closure {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} ⊆ Metric.ball (0 : E n) 3 := by
  refine (closure_mono (Set.sep_subset _ _)).trans ((Metric.closure_ball_subset_closedBall).trans ?_)
  intro x hx
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  linarith

/-- The flat portion is measurable. -/
theorem measurableSet_flat {n : ℕ} (j : Fin n) :
    MeasurableSet {x ∈ Metric.ball (0 : E n) 2 | x j = 0} :=
  Metric.isOpen_ball.measurableSet.inter
    (isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const).measurableSet

/-- A continuous linear map into `L²` commutes with subtraction almost everywhere. -/
theorem trace_sub_ae {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Measure α}
    (T : X →L[ℝ] Lp ℝ 2 σ) (u w : X) :
    (T (u - w) : α → ℝ) =ᵐ[σ] (T u : α → ℝ) - (T w : α → ℝ) := by
  rw [map_sub]
  exact Lp.coeFn_sub (T u) (T w)

/-- The zero-trace transfer in the `zeroOnFlat` form. -/
theorem zeroOnFlat_of_trace_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hHb : Bornology.IsBounded (H : Set (E n))) (hHL : Geometry.has_lipschitz_boundary H)
    (w : ↥(h1_subspace H))
    (h0 : (Section2.boundary_trace n hn H hHb hHL w : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0) :
    zeroOnFlat j H (w.val.fst : E n → ℝ) := by
  have hz := gt836_half_ball_zero_trace
  dsimp only [GT836TraceChart.gt836_half_ball_zero_trace_statement] at hz
  exact hz n hn j H hH hHb hHL w h0

/-- Step 1 (abstract form): with a `C¹` chart `Ψ` on `B(0,3)` (Lipschitz left inverse `χ`) mapping
the half ball `H` into `W` and the flat portion `T*` into `∂W` and into `G`, if `Tr u = F` on `G`, `U` is the
pullback of `u` and `Eh` realizes a `C¹` compactly supported `Ê` with `Ê = F ∘ Ψ` on `T*`, then
`U − Eh` satisfies the zero-trace clause on `T*`. -/
theorem zeroOnFlat_of_trace {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (W H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (hHb : Bornology.IsBounded (H : Set (E n))) (hHL : Geometry.has_lipschitz_boundary H)
    (Ψ χ : E n → E n) (L : ℝ) (hL : 0 < L)
    (hΨC : ContDiffOn ℝ 1 Ψ (Metric.ball 0 3))
    (hΨL : ∀ z ∈ Metric.ball (0 : E n) 3, ‖fderiv ℝ Ψ z‖ ≤ L)
    (hleft : ∀ z ∈ Metric.ball (0 : E n) 3, χ (Ψ z) = z)
    (hLip : LipschitzOnWith (Real.toNNReal L) χ (Ψ '' Metric.ball 0 3))
    (hmaps : Set.MapsTo Ψ (H : Set (E n)) (W : Set (E n))) (G : Set (E n))
    (hmapsT : Set.MapsTo Ψ {x ∈ Metric.ball (0 : E n) 2 | x j = 0} (frontier (W : Set (E n))))
    (hmapsG : Set.MapsTo Ψ {x ∈ Metric.ball (0 : E n) 2 | x j = 0} G)
    (u : ↥(h1_subspace W)) (F : E n → ℝ)
    (htr : (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict G] F)
    (U : ↥(h1_subspace H))
    (hU : (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))]
      (fun z => (u.val.fst : E n → ℝ) (Ψ z)))
    (Ê : E n → ℝ) (hÊ : ContDiff ℝ 1 Ê) (hÊc : HasCompactSupport Ê)
    (hÊT : ∀ z ∈ {x ∈ Metric.ball (0 : E n) 2 | x j = 0}, Ê z = F (Ψ z))
    (Eh : ↥(h1_subspace H))
    (hEh : (Eh.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))] Ê) :
    zeroOnFlat j H (((U - Eh : ↥(h1_subspace H)).val.fst : E n → ℝ)) := by
  set T : Set (E n) := {x ∈ Metric.ball (0 : E n) 2 | x j = 0} with hT
  have hTm : MeasurableSet T := measurableSet_flat j
  have hTfr : T ⊆ frontier (H : Set (E n)) := hH ▸ flat_subset_frontier j
  have hT3 : T ⊆ Metric.ball (0 : E n) 3 := fun x hx =>
    closure_halfBall_subset j (frontier_subset_closure (flat_subset_frontier j hx))
  have hcl : closure (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := hH ▸ closure_halfBall_subset j
  -- trace of the pullback: Tr U = (Tr u) ∘ Ψ on T*
  have h1 := gt836_trace_chart n hn W H hWb hWL hHb hHL Ψ χ (Metric.ball 0 3) T L
    Metric.isOpen_ball hcl hL hΨC hΨL hleft hLip hmaps hTfr
    hmapsT u U hU
  -- transport of `Tr u = F` from `G` to `T*`
  have h2 := ae_comp_of_lipschitz_inv (n - 1) hTm (hΨC.continuousOn.mono hT3)
    hmapsG (fun x hx => hleft x (hT3 hx))
    (hLip.mono (Set.image_mono hT3)) htr
  -- trace of the `C¹` realization
  have hTH := Classical.choose_spec (exists_unique_boundary_trace n hn H hHb hHL).exists
  have h3 : (Section2.boundary_trace n hn H hHb hHL Eh : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (H : Set (E n)))] Ê :=
    boundary_trace_ae_eq_of_contDiff_one hHb hHL _ hTH hÊ hÊc Eh hEh
  have h4 : (Section2.boundary_trace n hn H hHb hHL (U - Eh) : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (H : Set (E n)))]
      (Section2.boundary_trace n hn H hHb hHL U : E n → ℝ) -
        (Section2.boundary_trace n hn H hHb hHL Eh : E n → ℝ) := by
    exact trace_sub_ae _ U Eh
  have hmono : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict T ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (H : Set (E n))) := Measure.restrict_mono_set _ hTfr
  have h0 : (Section2.boundary_trace n hn H hHb hHL (U - Eh) : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict T] 0 := by
    filter_upwards [h1, h2, h3.filter_mono (ae_mono hmono), h4.filter_mono (ae_mono hmono),
      ae_restrict_mem hTm] with x e1 e2 e3 e4 hx
    have e5 := hÊT x hx
    have e6 : (Section2.boundary_trace n hn H hHb hHL U : E n → ℝ) x -
        (Section2.boundary_trace n hn H hHb hHL Eh : E n → ℝ) x = 0 := by
      linarith only [e1, e2, e3, e5]
    exact e4.trans e6
  exact zeroOnFlat_of_trace_zero hn j H hH hHb hHL (U - Eh) h0

end PaperFormalization.Internal.GT836V11

end
