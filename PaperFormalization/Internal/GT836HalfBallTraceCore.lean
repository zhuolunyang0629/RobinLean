module

public import PaperFormalization.Internal.GT836HalfBallTraceExtension
public import PaperFormalization.Internal.GT836HalfBallTraceMollify
public import PaperFormalization.Internal.GT836HalfBallTraceConvergence
public import PaperFormalization.Internal.ShiftedPositivePart
public import PaperFormalization.Internal.SmoothH1

/-! # V09b: positive parts and the approximation core

The positive part of `ε u` keeps zero trace on `T*`; an `H¹` function with zero trace on `T*` is the
`H¹(W*)` limit of `C^∞` functions vanishing on a strip `{x_j < s}`; these satisfy the pointwise
clauses of `zeroOnT`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

open PaperFormalization.Sobolev in
/-- The positive part of `ε u` is in `H¹` and its trace vanishes where that of `u` does. -/
theorem signed_positive_part {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (u : h1_subspace W)
    (htr : (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0) (ε : ℝ) :
    ∃ w : h1_subspace W,
      (w.val.fst : E n → ℝ) =ᵐ[volume.restrict (W : Set (E n))]
        (fun x => max (ε * (u.val.fst : E n → ℝ) x) 0) ∧
      (Section2.boundary_trace n hn W hWb hWL w : E n → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
          {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0 := by
  have hTW := halfBall_flat_subset_frontier j hW
  have hu'fst : ((ε • u).val.fst : E n → ℝ) =ᵐ[volume.restrict (W : Set (E n))]
      fun x => ε * (u.val.fst : E n → ℝ) x := by
    have : (ε • u).val.fst = ε • u.val.fst := rfl
    rw [this]
    filter_upwards [Lp.coeFn_smul ε u.val.fst] with x hx
    exact hx
  have htr' : (Section2.boundary_trace n hn W hWb hWL (ε • u) : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0 := by
    rw [map_smul]
    filter_upwards [(Lp.coeFn_smul ε (Section2.boundary_trace n hn W hWb hWL u)).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hTW)), htr] with x hx hx'
    exact hx.trans ((congrArg (fun a => ε • a) hx').trans (smul_zero ε))
  obtain ⟨w, hw1, -, hw3⟩ := exists_h1_shifted_positive_part hn hWb hWL (ε • u) 0
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw1, hu'fst] with x hx hx'
    exact hx.trans (by rw [hx', sub_zero])
  · filter_upwards [hw3.filter_mono (ae_mono (Measure.restrict_mono_set _ hTW)), htr'] with x hx hx'
    exact hx.trans (by rw [hx', Pi.zero_apply, sub_zero, max_self])

/-- The approximants satisfy the pointwise clauses of `zeroOnT`. -/
theorem approximant_props {n : ℕ} (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    {v : E n → ℝ} (hvs : ContDiff ℝ ∞ v) (hvm : MemLp v 2 volume)
    (hvgm : MemLp (gradient v) 2 volume) {s : ℝ} (hs : 0 < s)
    (hv0 : ∀ x : E n, x j < s → v x = 0) :
    ContinuousOn v (closure (W : Set (E n))) ∧
      ContinuousOn (gradient v) (closure (W : Set (E n))) ∧
      (∀ x ∈ (W : Set (E n)), HasFDerivAt v (innerSL ℝ (gradient v x)) x) ∧
      IsCompact (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v x ≠ 0}) ∧
      Disjoint (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v x ≠ 0})
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0} ∧
      PaperFormalization.Sobolev.has_weak_gradient_on W v (gradient v) ∧
      MemLp v 2 (volume.restrict (W : Set (E n))) ∧
      MemLp (gradient v) 2 (volume.restrict (W : Set (E n))) := by
  have hWsub : (W : Set (E n)) ⊆ Metric.closedBall (0 : E n) 2 := by
    rw [hW]; exact fun x hx => Metric.ball_subset_closedBall hx.1
  have hclW : closure (W : Set (E n)) ⊆ Metric.closedBall (0 : E n) 2 :=
    closure_minimal hWsub Metric.isClosed_closedBall
  have hcj : Continuous fun x : E n => x j := (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hv1 : ContDiff ℝ 1 v := hvs.of_le (by simp)
  refine ⟨hvs.continuous.continuousOn, ?_, ?_, ?_, ?_, ?_, hvm.restrict _, hvgm.restrict _⟩
  · exact ((InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      (hv1.continuous_fderiv one_ne_zero)).continuousOn
  · intro x _
    have hd := ((hv1.differentiable one_ne_zero) x).hasFDerivAt
    convert hd using 1
    ext y
    simp [inner_gradient_left]
  · have hbd : Bornology.IsBounded {x : E n | x ∈ closure (W : Set (E n)) ∧ v x ≠ 0} :=
      Metric.isBounded_closedBall.subset (fun x hx => hclW hx.1)
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
  · have hsub : closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v x ≠ 0} ⊆
        {x : E n | s ≤ x j} := by
      apply closure_minimal _ (isClosed_le continuous_const hcj)
      intro x hx
      by_contra hlt
      exact hx.2 (hv0 x (not_le.mp hlt))
    rw [Set.disjoint_left]
    intro x hx hxT
    have h1 : s ≤ x j := hsub hx
    have h2 : x j = 0 := hxT.2
    linarith
  · exact has_weak_gradient_on_gradient_of_contDiff W hv1

open PaperFormalization.Sobolev in
/-- Core of V09b: an `H¹` function on the half ball with zero trace on the flat part is the
`H¹` limit of smooth functions vanishing near the flat part. -/
theorem zero_trace_approx {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (w : h1_subspace W)
    (hwtr : (Section2.boundary_trace n hn W hWb hWL w : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0) :
    ∃ v : ℕ → E n → ℝ,
      (∀ k, ContDiff ℝ ∞ (v k) ∧ MemLp (v k) 2 volume ∧ MemLp (gradient (v k)) 2 volume ∧
        ∃ s : ℝ, 0 < s ∧ ∀ x : E n, x j < s → v k x = 0) ∧
      Tendsto (fun k => (eLpNorm (fun x => v k x - (w.val.fst : E n → ℝ) x) 2
        (volume.restrict (W : Set (E n)))).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k => (eLpNorm (fun x => gradient (v k) x - (w.val.snd : E n → E n) x) 2
        (volume.restrict (W : Set (E n)))).toReal) atTop (𝓝 0) := by
  have hWpos : ∀ x ∈ (W : Set (E n)), 0 < x j := fun x hx => by rw [hW] at hx; exact hx.2
  have hext := halfBall_zero_extension hn j hW hWb hWL w hwtr
  have hFm : MemLp ((W : Set (E n)).indicator (w.val.fst : E n → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hHm : MemLp ((W : Set (E n)).indicator (w.val.snd : E n → E n)) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hF0 : ∀ x : E n, x j ≤ 0 → (W : Set (E n)).indicator (w.val.fst : E n → ℝ) x = 0 :=
    fun x hx => Set.indicator_of_notMem (fun hxW => (not_lt.mpr hx) (hWpos x hxW)) _
  have hej : (PiLp.single 2 j (1 : ℝ) : E n) j = 1 := by simp
  have hen : ‖(PiLp.single 2 j (1 : ℝ) : E n)‖ = 1 := by simp
  have ht0 (k : ℕ) : 0 < (1 / ((k : ℝ) + 1)) / 2 := by positivity
  have ht2 (k : ℕ) : (1 / ((k : ℝ) + 1)) / 2 ≤ 1 / 2 := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have htlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht0⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have hpos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose v hvs hvm hvgm hv0 hvf hvg using fun k => halfBall_smooth_approx_fixed j hW hej hen hF0
    hext hFm hHm (ht0 k) (ht2 k) (hpos k)
  refine ⟨v, fun k => ⟨hvs k, hvm k, hvgm k, _, half_pos (ht0 k), hv0 k⟩, ?_, ?_⟩
  · have h := tendsto_scalar_of_dil hFm _ ht0 ht2 htlim hvm hvf
    refine h.congr (fun k => ?_)
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
    rw [Set.indicator_of_mem hxW]
  · have h := tendsto_gradient_of_dil hHm _ ht0 ht2 htlim hvgm hvg
    refine h.congr (fun k => ?_)
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
    rw [Set.indicator_of_mem hxW]

end PaperFormalization.Internal.GT836TraceChart

end
