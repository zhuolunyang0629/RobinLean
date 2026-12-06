module

public import PaperFormalization.Internal.GT836BundleC1BetaComp
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Sequences

/-! # Chart-inverse transfer of a flat `C¹,β` estimate (input-free)

`gt836_v10_ball_subset_chart`: a chart image contains a uniform ball (continuation argument).
`gt836_v10_transfer`: transfer of the flat estimate's output `V` on the half ball back to `V ∘ χ` on
`W ∩ B(0, s/(16L))`, with the a.e. identification through `Ψ` (null sets map to null sets). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- A chart `Ψ : B(0, s) → D` onto an open set, with `Ψ 0 = 0` and an `L`-Lipschitz inverse `χ`
on `D` (`χ 0 = 0`), covers the uniform ball `B(0, s / (2L))` (continuation argument: `D ∩ B` is open
and relatively closed in the connected ball `B`). -/
theorem gt836_v10_ball_subset_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {s L : ℝ} (hs : 0 < s) (hL : 0 < L) {D : Set E} (hD : IsOpen D)
    {Ψ χ : E → E} (hmaps : Set.MapsTo Ψ (Metric.ball 0 s) D) (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    (hΨc : ContinuousOn Ψ (Metric.ball 0 s)) (hχL : LipschitzOnWith (Real.toNNReal L) χ D)
    (hΨ0 : Ψ 0 = 0) (hχ0 : χ 0 = 0) :
    Metric.ball (0 : E) (s / (2 * L)) ⊆ D := by
  have h0D : (0 : E) ∈ D := hΨ0 ▸ hmaps (Metric.mem_ball_self hs)
  have hB0 : (0 : E) ∈ Metric.ball (0 : E) (s / (2 * L)) := Metric.mem_ball_self (by positivity)
  refine IsPreconnected.subset_of_closure_inter_subset Metric.isPreconnected_ball hD ⟨0, hB0, h0D⟩ ?_
  rintro x ⟨hxcl, hxB⟩
  have hx' : x ∈ closure (Metric.ball (0 : E) (s / (2 * L)) ∩ D) :=
    Metric.isOpen_ball.inter_closure ⟨hxB, hxcl⟩
  obtain ⟨xs, hxsBD, hxs⟩ := mem_closure_iff_seq_limit.1 hx'
  have hbound : ∀ k, χ (xs k) ∈ Metric.closedBall (0 : E) (s / 2) := by
    intro k
    have h := hχL.dist_le_mul (xs k) (hxsBD k).2 0 h0D
    rw [hχ0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hL.le] at h
    have hk : ‖xs k‖ < s / (2 * L) := by simpa using (hxsBD k).1
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖χ (xs k)‖ ≤ L * ‖xs k‖ := h
      _ ≤ L * (s / (2 * L)) := mul_le_mul_of_nonneg_left hk.le hL.le
      _ = s / 2 := by field_simp
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) (s / 2)).tendsto_subseq hbound
  have hys : y ∈ Metric.ball (0 : E) s := by
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hΨy : Tendsto (Ψ ∘ ((fun k => χ (xs k)) ∘ φ)) atTop (𝓝 (Ψ y)) :=
    ((hΨc y hys).continuousAt (Metric.isOpen_ball.mem_nhds hys)).tendsto.comp hlim
  have heq : Ψ ∘ ((fun k => χ (xs k)) ∘ φ) = xs ∘ φ :=
    funext fun k => hΨχ _ (hxsBD (φ k)).2
  rw [heq] at hΨy
  have hxy : x = Ψ y := tendsto_nhds_unique (hxs.comp hφ.tendsto_atTop) hΨy
  rw [hxy]
  exact hmaps hys

/-- Transfer of a flat `C¹,β` estimate back through the chart inverse: if `V` is a `C¹`
representative of `f ∘ Ψ` on the half ball `H = B(0, s/8) ∩ {y_j > 0}` with
`section2C1BetaNorm ≤ K`, then `V ∘ χ` is a `C¹` representative of `f` on `W ∩ B(0, s/(16L))` with
`section2C1BetaNorm ≤ (1 + L + L^{1+β} + L) K`. Chart hypotheses as produced by the conormal chart. -/
theorem gt836_v10_transfer {n : ℕ} (β : ℝ≥0) (hβ : 0 < β) (j : Fin n) {s L : ℝ} (hs : 0 < s)
    (hL : 0 < L) {W D : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hD : IsOpen D)
    {Ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hmaps : Set.MapsTo Ψ (Metric.ball 0 s) D) (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    (hΨC : ContDiffOn ℝ 1 Ψ (Metric.ball 0 s)) (hχC : ContDiffOn ℝ 1 χ D)
    (hχL : LipschitzOnWith (Real.toNNReal L) χ D) (hDχ : ∀ x ∈ D, ‖fderiv ℝ χ x‖ ≤ L)
    (hHχ : eHolderNorm β (fun x : D => fderiv ℝ χ x) ≤ ENNReal.ofReal L)
    (hΨ0 : Ψ 0 = 0) (hχ0 : χ 0 = 0) (hside : ∀ x ∈ D, x ∈ W → 0 < χ x j)
    (f V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : ∀ y ∈ {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j},
      DifferentiableAt ℝ V y)
    (hVC : ContDiffOn ℝ 1 V {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j})
    (hVae : V =ᵐ[volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j}]
      (f ∘ Ψ)) (K : ℝ≥0∞)
    (hVb : section2C1BetaNorm β {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j}
      ⟨V, hV⟩ ≤ K) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ W ∩ Metric.ball 0 (s / (16 * L)),
        DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (W ∩ Metric.ball 0 (s / (16 * L))) ∧
      v =ᵐ[volume.restrict (W ∩ Metric.ball 0 (s / (16 * L)))] f ∧
      section2C1BetaNorm β (W ∩ Metric.ball 0 (s / (16 * L))) ⟨v, hv⟩ ≤
        ENNReal.ofReal (1 + L + L ^ (1 + (β : ℝ)) + L) * K := by
  set H : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Metric.ball 0 (s / 8) | 0 < y j} with hHdef
  set S : Set (EuclideanSpace ℝ (Fin n)) := W ∩ Metric.ball 0 (s / (16 * L)) with hSdef
  have hSo : IsOpen S := hW.inter Metric.isOpen_ball
  have hBD := gt836_v10_ball_subset_chart hs hL hD hmaps hΨχ hΨC.continuousOn hχL hΨ0 hχ0
  have hSD : S ⊆ D := fun x hx => hBD (Metric.ball_subset_ball
    (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) hx.2)
  have hmapsS : Set.MapsTo χ S H := by
    intro x hx
    refine ⟨?_, hside x (hSD hx) hx.1⟩
    have h := hχL.dist_le_mul x (hSD hx) 0 (hBD (Metric.mem_ball_self (by positivity)))
    rw [hχ0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hL.le] at h
    have hx2 : ‖x‖ < s / (16 * L) := by simpa using hx.2
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖χ x‖ ≤ L * ‖x‖ := h
      _ < L * (s / (16 * L)) := mul_lt_mul_of_pos_left hx2 hL
      _ = s / 16 := by field_simp
      _ < s / 8 := by linarith
  have hvC : ContDiffOn ℝ 1 (V ∘ χ) S := hVC.comp (hχC.mono hSD) hmapsS
  have hv : ∀ x ∈ S, DifferentiableAt ℝ (V ∘ χ) x := fun x hx =>
    (hvC.differentiableOn one_ne_zero x hx).differentiableAt (hSo.mem_nhds hx)
  refine ⟨V ∘ χ, hv, hvC, ?_, ?_⟩
  · -- a.e. equality: `Ψ` maps null sets to null sets
    have hcj : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
    have hHo : IsOpen H := Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)
    have hHm : MeasurableSet H := hHo.measurableSet
    have hHs : H ⊆ Metric.ball 0 s := fun y hy => Metric.ball_subset_ball (by linarith) hy.1
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hSo.measurableSet]
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hHm] at hVae
    have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hΨC.differentiableOn one_ne_zero).mono
        ((Set.inter_subset_right).trans hHs)) hVae
    refine measure_mono_null ?_ hnull
    rintro x ⟨hxne, hxS⟩
    refine ⟨χ x, ⟨?_, hmapsS hxS⟩, hΨχ x (hSD hxS)⟩
    intro h
    apply hxne
    simp only [Function.comp_apply] at h ⊢
    rw [h, hΨχ x (hSD hxS)]
  · have hHS : Section3.section3HolderSeminorm β S (fderiv ℝ χ) ≤ ENNReal.ofReal L := by
      rw [section3HolderSeminorm_le_iff_all_pairs β S _ L hL.le]
      have hD' := (section3HolderSeminorm_le_iff_all_pairs β D (fderiv ℝ χ) L hL.le).1 hHχ
      intro x y
      exact hD' ⟨x.1, hSD x.2⟩ ⟨y.1, hSD y.2⟩
    exact (GT836Bundle.gt836_c1beta_comp n β hβ S H V χ L L hL.le hL.le hmapsS
      (fun x hx => (hχC.differentiableOn one_ne_zero x (hSD hx)).differentiableAt
        (hD.mem_nhds (hSD hx)))
      (hχL.mono hSD) (fun x hx => hDχ x (hSD hx)) hHS hV hv).trans
      (mul_le_mul' le_rfl hVb)

end PaperFormalization.Internal

end
