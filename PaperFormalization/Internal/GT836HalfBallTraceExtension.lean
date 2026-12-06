module

public import PaperFormalization.Internal.GT836HalfBallTraceGreen
public import PaperFormalization.Internal.GT836HalfBallTracePairing
public import PaperFormalization.Internal.TraceLocalityRestriction
public import PaperFormalization.Internal.LipschitzBoundaryMeasure
public import PaperFormalization.Internal.H1GraphAlgebra
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.DenseEmbedding

/-! # V09b: zero extension across the flat part

By density of ambient smooth functions and trace continuity, Green's formula holds for `H¹` functions
on the half ball with the boundary term `∫_{T*} ψ Tr(w) dσ`; when the trace vanishes on `T*`, the
zero extension of `w` has the zero-extended weak gradient on the whole ball `B₂`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

open PaperFormalization.Sobolev in
/-- Continuity of the volume side of Green's formula on `H¹(W)`. -/
theorem green_lhs_continuous {n : ℕ} {W : O n} (hWb : Bornology.IsBounded (W : Set (E n)))
    {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : E n) :
    Continuous fun z : h1_subspace W =>
      (∫ x in (W : Set (E n)), ψ x * inner ℝ v (z.val.snd x)) +
        ∫ x in (W : Set (E n)), fderiv ℝ ψ x v * z.val.fst x := by
  haveI : IsFiniteMeasure (volume.restrict (W : Set (E n))) :=
    isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hDψc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψs : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] ℝ => L v) (by simp)
  have hB : MemLp (fun x => ψ x • v) 2 (volume.restrict (W : Set (E n))) :=
    ((hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport hψc.smul_right).restrict _
  have hD : MemLp (fun x => fderiv ℝ ψ x v) 2 (volume.restrict (W : Set (E n))) :=
    (hDψc.memLp_of_hasCompactSupport hDψs).restrict _
  have hfst : Continuous fun z : h1_subspace W => z.val.fst :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa using (dist_comp_le a b).1).continuous
  have hsnd : Continuous fun z : h1_subspace W => z.val.snd :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa using (dist_comp_le a b).2).continuous
  have heq : (fun z : h1_subspace W =>
      (∫ x in (W : Set (E n)), ψ x * inner ℝ v (z.val.snd x)) +
        ∫ x in (W : Set (E n)), fderiv ℝ ψ x v * z.val.fst x) =
      fun z => inner ℝ (hB.toLp _) z.val.snd + inner ℝ (hD.toLp _) z.val.fst := by
    funext z
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hB.coeFn_toLp] with x hx
      exact ((congrArg (fun a => inner ℝ a (z.val.snd x)) hx).trans
        (by rw [inner_smul_left, conj_trivial])).symm
    · refine integral_congr_ae ?_
      filter_upwards [hD.coeFn_toLp] with x hx
      exact ((congrArg (fun a => inner ℝ a (z.val.fst x)) hx).trans
        (by rw [RCLike.inner_apply, conj_trivial, mul_comm])).symm
  rw [heq]
  exact (continuous_const.inner hsnd).add (continuous_const.inner hfst)

open PaperFormalization.Sobolev in
/-- Continuity of the boundary side of Green's formula on `H¹(W)`. -/
theorem green_rhs_continuous {n : ℕ} (hn : 2 ≤ n) {W : O n}
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    {T : Set (E n)} (hTm : MeasurableSet T) (hTW : T ⊆ frontier (W : Set (E n)))
    {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (c : ℝ) :
    Continuous fun z : h1_subspace W =>
      -(c * ∫ x, ψ x * (Section2.boundary_trace n hn W hWb hWL z : E n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict T) := by
  have hfin : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
      (frontier (W : Set (E n)))) := isFiniteMeasure_restrict.mpr
    (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hWb hWL).ne
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hP := memLp_indicator_of_bound (μ := (Measure.euclideanHausdorffMeasure (n - 1) :
    Measure (E n)).restrict (frontier (W : Set (E n)))) hTm hψ.continuous.aestronglyMeasurable hC
  have hcont := continuous_pairing_comp hP (Section2.boundary_trace n hn W hWb hWL).continuous
  refine ((hcont.const_mul c).neg).congr fun z => ?_
  rw [integral_restrict_eq_indicator hTm hTW]
  rfl

open PaperFormalization.Sobolev in
/-- Green's formula on the dense range of ambient smooth functions. -/
theorem green_on_smooth {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψB : tsupport ψ ⊆ Metric.ball (0 : E n) 2) (v : E n)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) (z : h1_subspace W)
    (hz1 : (z.val.fst : E n → ℝ) =ᵐ[volume.restrict (W : Set (E n))] φ)
    (hz2 : (z.val.snd : E n → E n) =ᵐ[volume.restrict (W : Set (E n))] gradient φ) :
    (∫ x in (W : Set (E n)), ψ x * inner ℝ v (z.val.snd x)) +
        ∫ x in (W : Set (E n)), fderiv ℝ ψ x v * z.val.fst x =
      -(v j * ∫ x, ψ x * (Section2.boundary_trace n hn W hWb hWL z : E n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
          {x ∈ Metric.ball (0 : E n) 2 | x j = 0}) := by
  have hTW := halfBall_flat_subset_frontier j hW
  have hTr := Classical.choose_spec (exists_unique_boundary_trace n hn W hWb hWL).exists
  have htr : (Section2.boundary_trace n hn W hWb hWL z : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] φ :=
    (hTr φ φ.contDiff φ.hasCompactSupport z hz1).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hTW))
  have hφ1 : ContDiff ℝ 1 (φ : E n → ℝ) := φ.contDiff.of_le (by simp)
  have hG := halfBall_green_smooth j hψ hψc hψB hφ1 v
  rw [← hW] at hG
  have hs1 : ∫ x in (W : Set (E n)), ψ x * inner ℝ v (z.val.snd x) =
      ∫ x in (W : Set (E n)), ψ x * inner ℝ v (gradient φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hz2] with x hx
    exact congrArg (fun a => ψ x * inner ℝ v a) hx
  have hs2 : ∫ x in (W : Set (E n)), fderiv ℝ ψ x v * z.val.fst x =
      ∫ x in (W : Set (E n)), fderiv ℝ ψ x v * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hz1] with x hx
    exact congrArg (fun a => fderiv ℝ ψ x v * a) hx
  have hs3 : ∫ x, ψ x * (Section2.boundary_trace n hn W hWb hWL z : E n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
          {x ∈ Metric.ball (0 : E n) 2 | x j = 0} =
      ∫ x, ψ x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
          {x ∈ Metric.ball (0 : E n) 2 | x j = 0} := by
    refine integral_congr_ae ?_
    filter_upwards [htr] with x hx
    exact congrArg (fun a => ψ x * a) hx
  rw [hs1, hs2, hs3]
  exact hG

open PaperFormalization.Sobolev in
/-- Green's formula on the half ball with zero trace on the flat part: the boundary term vanishes. -/
theorem halfBall_green_h1 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (w : h1_subspace W)
    (hw : (Section2.boundary_trace n hn W hWb hWL w : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψB : tsupport ψ ⊆ Metric.ball (0 : E n) 2) (v : E n) :
    ∫ x in (W : Set (E n)), ψ x * inner ℝ v (w.val.snd x) =
      -∫ x in (W : Set (E n)), fderiv ℝ ψ x v * w.val.fst x := by
  obtain ⟨e, he, -, hdense⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hWb hWL
  have hcj : Continuous fun x : E n => x j := (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hTm : MeasurableSet {x ∈ Metric.ball (0 : E n) 2 | x j = 0} :=
    show MeasurableSet (Metric.ball (0 : E n) 2 ∩ {x : E n | x j = 0}) from
      Metric.isOpen_ball.measurableSet.inter (isClosed_eq hcj continuous_const).measurableSet
  have hall := hdense.equalizer (green_lhs_continuous hWb hψ hψc v)
    (green_rhs_continuous hn hWb hWL hTm (halfBall_flat_subset_frontier j hW) hψ hψc (v j))
    (funext fun φ => green_on_smooth hn j hW hWb hWL hψ hψc hψB v φ (e φ) (he φ).1 (he φ).2)
  have hwz := congrFun hall w
  have hz : ∫ x, ψ x * (Section2.boundary_trace n hn W hWb hWL w : E n → ℝ) x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0} = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hw] with x hx
      exact (congrArg (fun a => ψ x * a) hx).trans (mul_zero _)
  beta_reduce at hwz
  rw [hz, mul_zero, neg_zero] at hwz
  linarith

open PaperFormalization.Sobolev in
/-- Zero extension across the flat part: with zero trace on `T*`, the zero extension of `w` from the
half ball has the zero-extended weak gradient on the whole ball `B₂`. -/
theorem halfBall_zero_extension {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (w : h1_subspace W)
    (hw : (Section2.boundary_trace n hn W hWb hWL w : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0) :
    has_weak_gradient_on (⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩ : O n)
      ((W : Set (E n)).indicator (w.val.fst : E n → ℝ))
      ((W : Set (E n)).indicator (w.val.snd : E n → E n)) := by
  haveI : IsFiniteMeasure (volume.restrict (W : Set (E n))) :=
    isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hWm : MeasurableSet (W : Set (E n)) := W.isOpen.measurableSet
  have h1 : Integrable ((W : Set (E n)).indicator (w.val.fst : E n → ℝ)) :=
    (integrable_indicator_iff hWm).mpr ((Lp.memLp w.val.fst).integrable one_le_two)
  have h2 : Integrable ((W : Set (E n)).indicator (w.val.snd : E n → E n)) :=
    (integrable_indicator_iff hWm).mpr ((Lp.memLp w.val.snd).integrable one_le_two)
  refine ⟨h1.locallyIntegrable.locallyIntegrableOn _, h2.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro v φ
  have hφderiv (x : E n) : (TestFunction.lineDerivCLM ℝ v φ :
      TestFunction (⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩ : O n) ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ le_top]
  have hG := halfBall_green_h1 hn j hW hWb hWL w hw (ψ := φ) (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport φ.tsupport_subset v
  have hl : (∫ x, φ x * inner ℝ v ((W : Set (E n)).indicator (w.val.snd : E n → E n) x)) =
      ∫ x in (W : Set (E n)), φ x * inner ℝ v (w.val.snd x) := by
    rw [← integral_indicator hWm]
    congr 1
    funext x
    by_cases hx : x ∈ (W : Set (E n))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hr : (∫ x, (TestFunction.lineDerivCLM ℝ v φ :
      TestFunction (⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩ : O n) ℝ ⊤) x *
        (W : Set (E n)).indicator (w.val.fst : E n → ℝ) x) =
      ∫ x in (W : Set (E n)), fderiv ℝ φ x v * w.val.fst x := by
    rw [← integral_indicator hWm]
    congr 1
    funext x
    rw [hφderiv]
    by_cases hx : x ∈ (W : Set (E n))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [hl, hr]
  exact hG

end PaperFormalization.Internal.GT836TraceChart

end
