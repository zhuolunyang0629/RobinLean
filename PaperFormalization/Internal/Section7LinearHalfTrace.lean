module

public import PaperFormalization.Internal.Section7LinearTraceRefl
public import PaperFormalization.Internal.Section7LinearHalf
public import PaperFormalization.Internal.Section5UHLocalTraceMulTrace
public import PaperFormalization.Internal.CompactSmoothCutoff

/-! # Section 7, Lemma 7.3: the trace of the half-space cut

Multiplication by a smooth compactly supported `χ` commutes with the trace
(`section5UH_boundary_trace_mul_cutoff`). With `χ` vanishing on `{x_j ≤ 0}`, `χ z = χ w`, so `χ Tr z = χ Tr w`;
with `χ` vanishing on `{x_j > 0}`, `χ z = 0`, so `χ Tr z = 0`. Normal cutoffs times a cutoff `θ = 1` on
`closure W` give `Tr z = Tr w` on `{x_j > 0}` and `Tr z = 0` on `{x_j < 0}`; the rest of the frontier is null. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- For a smooth compactly supported `χ`, `χ Tr z = Tr (M z)` where `M` multiplies by `χ`, and `M z` depends
only on `χ z.fst`. -/
theorem section7_linear_trace_mul_eq {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (z w : ↥(h1_subspace W))
    (hzw : (fun x => χ x * (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) =ᵐ[volume.restrict
      (W : Set (EuclideanSpace ℝ (Fin n)))] fun x => χ x * (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    (fun x => χ x * (Section2.boundary_trace n hn W hb hl z : EuclideanSpace ℝ (Fin n) → ℝ) x) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      fun x => χ x * (Section2.boundary_trace n hn W hb hl w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  obtain ⟨M, hM⟩ := section5UH_exists_h1_mul_clm (W := W) hχ hc
  have hMzw : M z = M w :=
    section7_linear_h1_eq_of_fst (M z) (M w) (((hM z).trans hzw).trans (hM w).symm)
  have hz := section5UH_boundary_trace_mul_cutoff hn hb hl hχ hc M hM z
  have hw := section5UH_boundary_trace_mul_cutoff hn hb hl hχ hc M hM w
  have hT : (Section2.boundary_trace n hn W hb hl (M z) : EuclideanSpace ℝ (Fin n) → ℝ) =
      (Section2.boundary_trace n hn W hb hl (M w) : EuclideanSpace ℝ (Fin n) → ℝ) :=
    congrArg (fun t => ((Section2.boundary_trace n hn W hb hl t : Lp ℝ 2 _) :
      EuclideanSpace ℝ (Fin n) → ℝ)) hMzw
  exact hz.symm.trans ((Filter.EventuallyEq.of_eq hT).trans hw)

/-- The upper normal cutoff does not see the cut. -/
theorem section7_linear_cut_upper_ae {n : ℕ} (j : Fin n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (m : ℕ) (θ z w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hz : z =ᵐ[μ] {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator w) :
    (fun x => (gt836ReflectionCutoff j m x * θ x) * z x) =ᵐ[μ]
      fun x => (gt836ReflectionCutoff j m x * θ x) * w x := by
  filter_upwards [hz] with x hx
  by_cases hxP : 0 < x j
  · simp only [hx, indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin n) | 0 < x j} from hxP)]
  · simp only [(section7_linear_cutoff_nonpos j m (le_of_not_gt hxP)).1, zero_mul]

/-- The lower normal cutoff kills the cut. -/
theorem section7_linear_cut_lower_ae {n : ℕ} (j : Fin n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (m : ℕ) (θ z w o : EuclideanSpace ℝ (Fin n) → ℝ)
    (hz : z =ᵐ[μ] {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator w) (ho : o =ᵐ[μ] 0) :
    (fun x => (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) * z x) =ᵐ[μ]
      fun x => (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) * o x := by
  filter_upwards [hz, ho] with x hx h0
  have h0' : o x = 0 := h0
  by_cases hxP : 0 < x j
  · have hRx : gt836ReflectionIsometry j x j ≤ 0 := by
      simp only [gt836ReflectionIsometry_apply, ite_true]
      linarith
    simp only [(section7_linear_cutoff_nonpos j m hRx).1, zero_mul]
  · simp only [hx, h0', indicator_of_notMem
      (show x ∉ {x : EuclideanSpace ℝ (Fin n) | 0 < x j} from hxP), mul_zero]

/-- Pointwise conclusion from the two cutoff families. -/
theorem section7_linear_half_trace_pointwise {n : ℕ} (j : Fin n) (θ tz tw tzero : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hθx : θ x = 1) (hx : x j ≠ 0) (h0 : tzero x = 0)
    (h1 : ∀ m : ℕ, (gt836ReflectionCutoff j m x * θ x) * tz x = (gt836ReflectionCutoff j m x * θ x) * tw x)
    (h2 : ∀ m : ℕ, (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) * tz x =
      (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) * tzero x) :
    tz x = {y : EuclideanSpace ℝ (Fin n) | 0 < y j}.indicator tw x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · obtain ⟨m, hm⟩ := (gt836ReflectionCutoff_eventually_one j
      (show 0 < gt836ReflectionIsometry j x j by
        simp only [gt836ReflectionIsometry_apply, ite_true]; linarith)).exists
    have h := h2 m
    rw [hm.1, hθx, h0, one_mul, one_mul, mul_zero] at h
    rw [indicator_of_notMem (show x ∉ {y : EuclideanSpace ℝ (Fin n) | 0 < y j} from
      not_lt.2 hneg.le)]
    exact h
  · obtain ⟨m, hm⟩ := (gt836ReflectionCutoff_eventually_one j hpos).exists
    have h := h1 m
    rw [hm.1, hθx, one_mul, one_mul, one_mul] at h
    rw [indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin n) | 0 < y j} from hpos)]
    exact h

/-- The trace of the half-space cut is the cut of the trace. -/
theorem section7_linear_half_trace : section7_linear_half_trace_statement := by
  intro n hn j W hb hl hnull w z hz
  let σ := (Measure.euclideanHausdorffMeasure (n - 1) :
    Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  obtain ⟨θ, hθ, hθc, -, hθ1, -, -⟩ := exists_contDiff_compact_cutoff_of_isCompact
    (U := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) hb.isCompact_closure
    (subset_univ _)
  have hθW : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), θ x = 1 := fun x hx =>
    (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hup : ∀ m : ℕ, (fun x => (gt836ReflectionCutoff j m x * θ x) *
      (Section2.boundary_trace n hn W hb hl z : _ → ℝ) x) =ᵐ[σ]
      fun x => (gt836ReflectionCutoff j m x * θ x) *
        (Section2.boundary_trace n hn W hb hl w : _ → ℝ) x := fun m =>
    section7_linear_trace_mul_eq hn hb hl ((gt836ReflectionCutoff_contDiff j m).mul hθ)
      hθc.mul_left z w (section7_linear_cut_upper_ae j m θ _ _ hz)
  have hlow : ∀ m : ℕ, (fun x => (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) *
      (Section2.boundary_trace n hn W hb hl z : _ → ℝ) x) =ᵐ[σ]
      fun x => (gt836ReflectionCutoff j m (gt836ReflectionIsometry j x) * θ x) *
        (Section2.boundary_trace n hn W hb hl 0 : _ → ℝ) x := fun m =>
    section7_linear_trace_mul_eq hn hb hl
      (((gt836ReflectionCutoff_contDiff j m).comp (gt836ReflectionIsometry j).contDiff).mul hθ)
      hθc.mul_left z 0 (section7_linear_cut_lower_ae j m θ _ _ _ hz
        (Lp.coeFn_zero ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))))))
  have hT0 : (Section2.boundary_trace n hn W hb hl 0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] 0 :=
    (Filter.EventuallyEq.of_eq (congrArg (fun t : Lp ℝ 2 σ => (t : EuclideanSpace ℝ (Fin n) → ℝ))
      (map_zero (Section2.boundary_trace n hn W hb hl)))).trans (Lp.coeFn_zero ℝ 2 σ)
  have hne : ∀ᵐ x ∂σ, x ∉ {x : EuclideanSpace ℝ (Fin n) | x j = 0} := by
    apply measure_eq_zero_iff_ae_notMem.1
    rw [Measure.restrict_apply (isClosed_eq (by fun_prop) continuous_const).measurableSet,
      inter_comm]
    exact hnull
  have hfr : ∀ᵐ x ∂σ, x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hlow, hT0, hne, hfr] with x h1 h2 h3 h4 h5
  exact section7_linear_half_trace_pointwise j θ _ _ _ x (hθW x (frontier_subset_closure h5)) h4 h3 h1 h2

end PaperFormalization.Internal

end
