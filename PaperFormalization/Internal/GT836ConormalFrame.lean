module

public import PaperFormalization.Internal.GT836ConormalFrameH1
public import PaperFormalization.Internal.GT836ConormalFrameNorms
public import PaperFormalization.Internal.GT836ConormalFrameGraph
public import PaperFormalization.Internal.GT836ConormalCoordPatchStatement
public import PaperFormalization.Internal.GT836ConormalCoverPatchStatement
public import PaperFormalization.Internal.GT836NormalizedFrame
public import PaperFormalization.Internal.GT836ConormalCover

/-! # Frame transport: boundary patch ⇐ coordinate patch

The frame normalisation gives `j` and the frame `K`; at a graph point `p = a + Q⁻¹(y₀, b y₀)` (`‖y₀‖ < r/(8(M+1))`, so
`‖p − a‖ < r/8`) the affine isometry `A ξ = p + Q⁻¹(K⁻¹ξ)` carries the coordinate epigraph of
`B ξ = b(y₀ + (K⁻¹ξ).fst) − b y₀` on `B(0, r/2)` onto `W`; the coordinate patch at `(n, j, β, r/8, 2M)` gives the estimate on
`A⁻¹W ∩ B(0, ρ)`, transported back to `W ∩ B(p, ρ)` with constant `3C`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- Frame transport: the coordinate patch (at `R = r/8`, `M' = 2M`, in the normalised frame)
gives the boundary patch lemma at every recentred graph point. -/
theorem gt836_v10_boundary_patch_of_coordinate_patch
    (hP2 : gt836_v10_coordinate_patch_statement) : gt836_v10_boundary_patch_statement := by
  intro hGT
  dsimp only
  intro n hn β hβ0 hβ1 r M hr hM
  obtain ⟨j, K, hKj, hKP⟩ := gt836_frame n hn
  obtain ⟨ρ, C', hρ, hC', hP⟩ :=
    hP2 hGT n hn j β hβ0 hβ1 (r / 8) (2 * M) (by positivity) (by positivity)
  dsimp only at hP
  refine ⟨ρ, 3 * C', hρ, by positivity, ?_⟩
  intro W hWb hWl a ha Q b hb0 hbC hbM hgraph u q hqc hN hid y₀ hy₀
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      L = K.symm.trans Q.symm := ⟨_, rfl⟩
  have hLξ : ∀ ξ, L ξ = Q.symm (K.symm ξ) := fun ξ => by rw [hL]; rfl
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin n), p = a + Q.symm (WithLp.toLp 2 (y₀, b y₀)) :=
    ⟨_, rfl⟩
  rw [← hp]
  -- numerics
  have hM1 : 0 < M + 1 := by linarith
  have hy₀' : ‖y₀‖ * (8 * (M + 1)) < r := (lt_div_iff₀ (by positivity)).1 hy₀
  have hy₀r : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg y₀]
  have hbabs := gt836_v10_frame_abs_le r M hM.le β b hb0 hbC hbM y₀ hy₀r
  have hsmall : ‖y₀‖ + |b y₀| < r / 8 := by nlinarith [norm_nonneg y₀]
  have hpa : dist p a < r / 8 := by
    have hnorm : ‖(WithLp.toLp 2 (y₀, b y₀) :
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))‖ ≤ ‖y₀‖ + |b y₀| := by
      have hsplit : (WithLp.toLp 2 (y₀, b y₀) : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) =
          WithLp.toLp 2 (y₀, 0) + WithLp.toLp 2 (0, b y₀) := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs]
    rw [dist_eq_norm, hp, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    linarith
  have hball : Metric.ball p (4 * (r / 8)) ⊆ Metric.ball a r :=
    Metric.ball_subset_ball' (by linarith)
  have hAball : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * (r / 8)),
      gt836V10FrameMap L p ξ ∈ Metric.ball a r := by
    intro ξ hξ
    rw [← gt836V10FrameMap_preimage_ball L p] at hξ
    exact hball hξ
  -- the transported data
  obtain ⟨u', hu'1, hu'2⟩ := gt836_v10_frame_h1 L p W u
  have hy₀s : ‖y₀‖ + 4 * (r / 8) ≤ r := by linarith [abs_nonneg (b y₀)]
  obtain ⟨hBC, hBnorm⟩ := gt836_v10_frame_graph_norm K β r M (4 * (r / 8)) hM.le (by positivity)
    b hbC hbM y₀ hy₀s
  have hBiff : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * (r / 8)),
      ξ ∈ (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ↔
        gt836V10FrameGraph K b y₀ (WithLp.toLp 2 (fun i => if i = j then 0 else ξ i)) < ξ j := by
    intro ξ hξ
    rw [gt836V10FrameGraph_proj K j hKP, gt836V10Frame_coord K j hKj ξ]
    have hξn : ‖ξ‖ < 4 * (r / 8) := mem_ball_zero_iff.1 hξ
    have hy : ‖(K.symm ξ).fst‖ ≤ ‖ξ‖ :=
      (WithLp.norm_fst_le (x := K.symm ξ)).trans (le_of_eq (K.symm.norm_map ξ))
    have ht : |(K.symm ξ).snd| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]
      exact (WithLp.norm_snd_le (x := K.symm ξ)).trans (le_of_eq (K.symm.norm_map ξ))
    have hA : gt836V10FrameMap L p ξ =
        a + Q.symm (WithLp.toLp 2 (y₀ + (K.symm ξ).fst, b y₀ + (K.symm ξ).snd)) := by
      have hK : K.symm ξ = WithLp.toLp 2 ((K.symm ξ).fst, (K.symm ξ).snd) := rfl
      rw [gt836V10FrameMap_apply, hLξ, hp, add_assoc, ← map_add]
      conv_lhs => rw [hK]
      rw [← WithLp.toLp_add 2 ((y₀, b y₀) : EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
        ((K.symm ξ).fst, (K.symm ξ).snd), Prod.mk_add_mk]
    have h1 : ‖y₀ + (K.symm ξ).fst‖ < r := by
      have := norm_add_le y₀ (K.symm ξ).fst
      linarith [abs_nonneg (b y₀)]
    have h2 : |b y₀ + (K.symm ξ).snd| < r := by
      have := abs_add_le (b y₀) (K.symm ξ).snd
      linarith [norm_nonneg y₀]
    change gt836V10FrameMap L p ξ ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [hA, hgraph _ _ h1 h2]
    unfold gt836V10FrameGraph
    constructor <;> intro h <;> linarith
  have hGG : ∀ ξ ∈ frontier (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩
      Metric.ball 0 (4 * (r / 8)),
      gt836V10FrameMap L p ξ ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r := by
    rintro ξ ⟨hξf, hξb⟩
    have hfr := (gt836V10FrameMap L p).toHomeomorph.preimage_frontier
      (W : Set (EuclideanSpace ℝ (Fin n)))
    rw [IsometryEquiv.coe_toHomeomorph] at hfr
    rw [gt836V10FrameOpens_coe, ← hfr] at hξf
    exact ⟨hξf, hAball ξ hξb⟩
  have hq'c : ContinuousOn (fun ξ => q (gt836V10FrameMap L p ξ))
      (frontier (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.ball 0 (4 * (r / 8))) :=
    hqc.comp (gt836V10FrameMap L p).continuous.continuousOn hGG
  have hN'b := (gt836_v10_frame_flux_le L p β _ _ hGG q).trans
    (le_of_eq (ENNReal.ofReal_toReal hN.ne).symm)
  have hid' := gt836_v10_frame_identity L p (n - 1) W (Metric.ball a r)
    (Metric.ball 0 (4 * (r / 8))) hAball u.val.snd q hid u'.val.snd hu'2
  obtain ⟨v', hv', hv'C, hv'ae, hv'b⟩ := hP (gt836V10FrameOpens L p W) (gt836V10FrameGraph K b y₀)
    (gt836V10FrameGraph_zero K b y₀) hBC (fun x _ => gt836V10FrameGraph_proj K j hKP b y₀ x)
    hBnorm hBiff u' (fun ξ => q (gt836V10FrameMap L p ξ)) hq'c _ ENNReal.toReal_nonneg hN'b hid'
  -- back to the physical patch
  have hmaps : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ,
      (gt836V10FrameMap L p).symm x ∈
        (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ := by
    rintro x ⟨hxW, hxb⟩
    refine ⟨?_, ?_⟩
    · change gt836V10FrameMap L p ((gt836V10FrameMap L p).symm x) ∈ (W : Set _)
      rw [IsometryEquiv.apply_symm_apply]; exact hxW
    · rw [← gt836V10FrameMap_preimage_ball L p]
      change gt836V10FrameMap L p ((gt836V10FrameMap L p).symm x) ∈ Metric.ball p ρ
      rw [IsometryEquiv.apply_symm_apply]; exact hxb
  have hPset : (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ =
      (gt836V10FrameMap L p).symm ⁻¹'
        ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ) := by
    ext x
    refine ⟨hmaps x, ?_⟩
    rintro ⟨hxW, hxb⟩
    rw [← gt836V10FrameMap_preimage_ball L p] at hxb
    change gt836V10FrameMap L p ((gt836V10FrameMap L p).symm x) ∈ (W : Set _) at hxW
    change gt836V10FrameMap L p ((gt836V10FrameMap L p).symm x) ∈ Metric.ball p ρ at hxb
    rw [IsometryEquiv.apply_symm_apply] at hxW hxb
    exact ⟨hxW, hxb⟩
  have hv : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ,
      DifferentiableAt ℝ (v' ∘ (gt836V10FrameMap L p).symm) x := fun x hx =>
    (hv' _ (hmaps x hx)).comp x (gt836V10FrameMap_symm_hasFDerivAt L p x).differentiableAt
  refine ⟨v' ∘ (gt836V10FrameMap L p).symm, hv, ?_, ?_, ?_⟩
  · exact hv'C.comp (gt836V10FrameMap_symm_contDiff L p).contDiffOn hmaps
  · have h1 : v' =ᵐ[volume.restrict
        ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ)]
        fun ξ => u.val.fst (gt836V10FrameMap L p ξ) :=
      hv'ae.trans (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hu'1)
    have hmp := (gt836V10FrameMap_symm_measurePreserving L p).restrict_preimage
      ((gt836V10FrameOpens L p W).isOpen.inter
        (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := ρ))).measurableSet
    rw [hPset]
    refine (hmp.quasiMeasurePreserving.ae_eq_comp h1).trans (Filter.Eventually.of_forall fun x => ?_)
    simp
  · calc section2C1BetaNorm β ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ)
          ⟨v' ∘ (gt836V10FrameMap L p).symm, hv⟩
        ≤ ENNReal.ofReal 3 * section2C1BetaNorm β
            ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ)
            ⟨v', hv'⟩ := gt836_v10_frame_back L p β hβ0 _ _ hmaps v' hv' hv
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal C' *
            (eLpNorm u'.val.fst ∞ (volume.restrict
              ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩
                Metric.ball 0 (4 * (r / 8)))) +
              ENNReal.ofReal (section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩
                  Metric.ball a r) q +
                section3HolderSeminorm β (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩
                  Metric.ball a r) q).toReal)) := by gcongr
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal C' *
            (eLpNorm u.val.fst ∞ (volume.restrict
              ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r)) +
              (section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩
                  Metric.ball a r) q +
                section3HolderSeminorm β (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩
                  Metric.ball a r) q))) := by
          gcongr
          · exact gt836_v10_frame_eLpNorm_le L p W _ (Lp.aestronglyMeasurable _) _ hu'1 _ _ hball
          · exact le_of_eq (ENNReal.ofReal_toReal hN.ne)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]

/-- The local conormal estimate from the coordinate patch (frame transport, cover and gluing). -/
theorem gt836_local_conormal_of_coordinate_patch
    (hP2 : gt836_v10_coordinate_patch_statement) : gt836_local_conormal_statement :=
  gt836_local_conormal_of_boundary_patch (gt836_v10_boundary_patch_of_coordinate_patch hP2)

end PaperFormalization.Internal

end
