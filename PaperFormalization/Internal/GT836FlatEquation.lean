module

public import PaperFormalization.Internal.GT836FlatEquationStatement
public import PaperFormalization.Internal.GT836FlatEquationGeometry
public import PaperFormalization.Internal.GT836FlatEquationAlgebra
public import PaperFormalization.Internal.GT836FlatEquationBoundary
public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.GT836BundleC1TestExtension
public import PaperFormalization.Internal.GT836GraphAreaCoord
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transformed conormal equation on the flat half ball (`gt836_flat_conormal_equation_statement`)

H¹ part: `has_weak_gradient_on_comp_diffeo` on `W ∩ D = Ψ(H_s)`. Identity: push a `C¹` test `ψ` on `B(0,s)`
to `1_D · (ψ ∘ χ)`, apply the physical identity (extended from smooth to `C¹` tests by the `C¹`-test extension lemma, using local
finiteness of `𝓗^{n-1}` on `∂W ∩ D = Ψ(T_s)` from the graph area formula), change variables `x = Ψ y` on the volume side
(`|det DΨ| · Dχ Dχᵀ = A`), and use the graph area formula on the boundary side
(`Ψ = id + b e_j` on the plane, `q̂ = (q ∘ Ψ) √(1 + ‖∇b‖²)`).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization

/-- Exactly `gt836_flat_conormal_equation_statement`. -/
theorem gt836_flat_conormal_equation : gt836_flat_conormal_equation_statement := by
  intro n j s r L hs hsr hL E e P Ts Hs W b D Ψ χ hHs hb hbP hW hD hBij hχΨ hΨχ hΨ hχ hΨL hχL
    hside hjet u q hq htest U DU A qh
  have hΨD : Set.MapsTo Ψ (Metric.ball (0 : E) s) (D : Set E) := hBij.mapsTo
  have hχb : ∀ x ∈ (D : Set E), χ x ∈ Metric.ball (0 : E) s :=
    fun x hx => gt836_v04b_chi_mem_ball hBij hχΨ hx
  have hmem : ∀ x ∈ (D : Set E), x ∈ (W : Set E) ↔ 0 < χ x j :=
    fun x hx => gt836_v04b_mem_iff hW hD hΨχ hside hχb hx
  have hΨc : ContinuousOn Ψ (Metric.ball (0 : E) s) := hΨ.continuousOn
  have hχc : ContinuousOn χ (D : Set E) := hχ.continuousOn
  have hfr : ∀ x ∈ (D : Set E), x ∈ frontier (W : Set E) ↔ χ x j = 0 :=
    fun x hx => gt836_v04b_mem_frontier_iff W.isOpen D.isOpen hmem hχc hΨc hΨD hχΨ hχb hΨχ hx
  have hHs_sub : (Hs : Set E) ⊆ Metric.ball (0 : E) s := by
    rw [hHs]; exact fun y hy => hy.1
  have hHsWD : Ψ '' (Hs : Set E) = (W : Set E) ∩ (D : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyb := hHs_sub hy
      refine ⟨?_, hΨD hyb⟩
      rw [hmem _ (hΨD hyb), hχΨ y hyb]
      rw [hHs] at hy
      exact hy.2
    · rintro ⟨hxW, hxD⟩
      refine ⟨χ x, ?_, hΨχ x hxD⟩
      rw [hHs]
      exact ⟨hχb x hxD, (hmem x hxD).1 hxW⟩
  -- H¹ pullback through the chart (`has_weak_gradient_on_comp_diffeo` on `W ∩ D`)
  have hu : Sobolev.has_weak_gradient_on W (u.val.fst : E → ℝ) (u.val.snd : E → E) := u.property
  have hWD : ((W ⊓ D : TopologicalSpace.Opens E) : Set E) = (W : Set E) ∩ (D : Set E) :=
    TopologicalSpace.Opens.coe_inf W D
  have hmeas_le : volume.restrict ((W ⊓ D : TopologicalSpace.Opens E) : Set E) ≤
      volume.restrict (W : Set E) :=
    Measure.restrict_mono (by rw [hWD]; exact Set.inter_subset_left) le_rfl
  have hX : Set.MapsTo Ψ (Hs : Set E) ((W ⊓ D : TopologicalSpace.Opens E) : Set E) := by
    intro y hy
    rw [hWD, ← hHsWD]
    exact ⟨y, hy, rfl⟩
  have hXinv : Set.MapsTo χ ((W ⊓ D : TopologicalSpace.Opens E) : Set E) (Hs : Set E) := by
    intro x hx
    rw [hWD] at hx
    rw [hHs]
    exact ⟨hχb x hx.2, (hmem x hx.2).1 hx.1⟩
  have hWDD : ((W ⊓ D : TopologicalSpace.Opens E) : Set E) ⊆ (D : Set E) := by
    rw [hWD]; exact Set.inter_subset_right
  obtain ⟨h1, h2, h3⟩ := has_weak_gradient_on_comp_diffeo (W ⊓ D) Hs Ψ χ hX hXinv
    (fun y hy => hχΨ y (hHs_sub hy)) (fun x hx => hΨχ x (hWDD hx))
    (hΨ.mono hHs_sub) (hχ.mono hWDD) L
    (fun y hy => hΨL y (hHs_sub hy)) (fun x hx => hχL x (hWDD hx))
    (u.val.fst : E → ℝ) (u.val.snd : E → E)
    ((Lp.memLp _).mono_measure hmeas_le) ((Lp.memLp _).mono_measure hmeas_le)
    (has_weak_gradient_on_mono hu inf_le_left)
  refine ⟨h3, h1, h2, ?_⟩
  -- the transformed conormal identity
  intro ψ hψ hψc hψs
  obtain ⟨hKc, hKD, hts⟩ := gt836_v04b_push_tsupport hΨc hΨD hΨχ hψc hψs
  have htsD : tsupport ((D : Set E).indicator (ψ ∘ χ)) ⊆ (D : Set E) := hts.trans hKD
  have hψt1 : ContDiff ℝ 1 ((D : Set E).indicator (ψ ∘ χ)) :=
    gt836_v04b_push_contDiff D.isOpen hχ hψ htsD
  have hψtc : HasCompactSupport ((D : Set E).indicator (ψ ∘ χ)) :=
    hKc.of_isClosed_subset (isClosed_tsupport _) hts
  -- the graph area formula and local finiteness on `∂W ∩ D` (for the `C¹`-test extension)
  have hsr4 : s ≤ 4 * r := by linarith
  have hgraph := gt836_v04b_graph j hsr4 b hb hbP
  have hloc := gt836_v04b_local_finite j hsr4 b hb hbP hχc hχb hΨχ hfr
    (fun y hy hyj => (hjet y hy hyj).1) hq
  -- the physical identity for the pushed `C¹` test
  have key := GT836Bundle.gt836_c1_test_extension n W D (u.val.snd : E → E) q
    ((Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict (frontier (W : Set E)))
    (Lp.memLp _) hloc htest ((D : Set E).indicator (ψ ∘ χ)) hψt1 hψtc htsD
  -- left side: restrict to `W ∩ D = Ψ '' Hs`, change variables
  have hL1 : (∫ x, inner ℝ (u.val.snd x) (gradient ((D : Set E).indicator (ψ ∘ χ)) x)
        ∂volume.restrict (W : Set E)) =
      ∫ x in Ψ '' (Hs : Set E),
        inner ℝ (u.val.snd x) (gradient ((D : Set E).indicator (ψ ∘ χ)) x) := by
    rw [hHsWD]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet
      Set.inter_subset_left ?_
    intro x hx
    have hx' : x ∉ tsupport ((D : Set E).indicator (ψ ∘ χ)) := fun h => hx.2 ⟨hx.1, htsD h⟩
    simp [gradient, fderiv_of_notMem_tsupport ℝ hx']
  have hΨdiff : ∀ y ∈ (Hs : Set E), HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) (Hs : Set E) y :=
    fun y hy => ((hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds (hHs_sub hy))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hL2 := integral_image_eq_integral_abs_det_fderiv_smul volume Hs.isOpen.measurableSet
    hΨdiff (hBij.injOn.mono hHs_sub)
    (fun x => inner ℝ (u.val.snd x) (gradient ((D : Set E).indicator (ψ ∘ χ)) x))
  have hL3 : (∫ y in (Hs : Set E), |(fderiv ℝ Ψ y).det| •
        inner ℝ (u.val.snd (Ψ y)) (gradient ((D : Set E).indicator (ψ ∘ χ)) (Ψ y))) =
      ∫ y, (∑ i, ∑ k, A i k y * DU y k *
        (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Hs : Set E) := by
    refine setIntegral_congr_fun Hs.isOpen.measurableSet (fun y hy => ?_)
    have hyb := hHs_sub hy
    dsimp only
    have hgrad : gradient ((D : Set E).indicator (ψ ∘ χ)) (Ψ y) =
        (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ ψ y).comp (fderiv ℝ χ (Ψ y))) := by
      have h := gt836_v04b_push_hasFDerivAt D.isOpen hχ hψ (hΨD hyb)
      rw [hχΨ y hyb] at h
      rw [gradient, h.fderiv]
    rw [hgrad, real_inner_comm, InnerProductSpace.toDual_symm_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    exact gt836_v04b_integrand_eq (fderiv ℝ χ (Ψ y)) (fderiv ℝ Ψ y)
      (gt836_v04b_fderiv_comp_inv D.isOpen hΨ hχ hΨD hχΨ hΨχ hyb) (fderiv ℝ ψ y)
      (u.val.snd (Ψ y)) _
  -- right side: the boundary integral through the graph area formula
  have hcont_j : Continuous fun z : E => z j := PiLp.continuous_apply 2 _ j
  have hSc : IsCompact (tsupport ψ ∩ {y : E | y j = 0}) :=
    hψc.inter_right (isClosed_eq hcont_j continuous_const)
  have hSTs : tsupport ψ ∩ {y : E | y j = 0} ⊆ Ts := fun y hy => ⟨hψs hy.1, hy.2⟩
  have hGΨ : ∀ y ∈ tsupport ψ ∩ {y : E | y j = 0}, Ψ y = y + b y • e :=
    fun y hy => (hjet y (hψs hy.1) hy.2).1
  have hGSfr : (fun y => y + b y • e) '' (tsupport ψ ∩ {y : E | y j = 0}) ⊆
      frontier (W : Set E) ∩ (D : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyb := hψs hy.1
    show y + b y • e ∈ _
    rw [← hGΨ y hy]
    exact ⟨(hfr _ (hΨD hyb)).2 (by rw [hχΨ y hyb]; exact hy.2), hΨD hyb⟩
  have hR1 : (∫ x, q x * (D : Set E).indicator (ψ ∘ χ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
          (frontier (W : Set E))) =
      ∫ x, q x * (D : Set E).indicator (ψ ∘ χ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
          ((fun y => y + b y • e) '' (tsupport ψ ∩ {y : E | y j = 0})) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
      (fun x hx => (hGSfr hx).1) ?_
    rintro x ⟨hxf, hxS⟩
    by_cases hxD : x ∈ (D : Set E)
    · have hψ0 : ψ (χ x) = 0 := by
        by_contra hne
        have hmemS : χ x ∈ tsupport ψ ∩ {y : E | y j = 0} :=
          ⟨subset_tsupport _ hne, (hfr x hxD).1 hxf⟩
        apply hxS
        refine ⟨χ x, hmemS, ?_⟩
        show χ x + b (χ x) • e = x
        rw [← hGΨ _ hmemS, hΨχ x hxD]
      simp [Set.indicator_of_mem hxD, hψ0]
    · simp [Set.indicator_of_notMem hxD]
  obtain ⟨-, hR2⟩ := hgraph _ hSc hSTs (fun x => q x * (D : Set E).indicator (ψ ∘ χ) x)
    ((hq.mono hGSfr).mul hψt1.continuous.continuousOn)
  have hR3 : (∫ y, (fun x => q x * (D : Set E).indicator (ψ ∘ χ) x) (y + b y • e) *
        Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
          (tsupport ψ ∩ {y : E | y j = 0})) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
          (tsupport ψ ∩ {y : E | y j = 0}) := by
    refine setIntegral_congr_fun hSc.isClosed.measurableSet (fun y hy => ?_)
    have hyb := hψs hy.1
    show q (y + b y • e) * (D : Set E).indicator (ψ ∘ χ) (y + b y • e) *
        Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2) = q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2) * ψ y
    rw [← hGΨ y hy, Set.indicator_of_mem (hΨD hyb), Function.comp_apply, hχΨ y hyb]
    ring
  have hTsm : MeasurableSet Ts :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_eq hcont_j continuous_const).measurableSet
  have hR4 : (∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict Ts) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
          (tsupport ψ ∩ {y : E | y j = 0}) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTsm hSTs ?_
    rintro y ⟨hyT, hyS⟩
    have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyS ⟨h, hyT.2⟩)
    simp [h0]
  exact hL3.symm.trans (hL2.symm.trans (hL1.symm.trans (key.trans (hR1.trans
    (hR2.trans (hR3.trans hR4.symm))))))

end PaperFormalization.Internal

end
