module

public import PaperFormalization.Internal.GT836ConormalFrameAffine
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Conormal frame transport: the recentred graph function in the normalised frame

`B ξ = b (y₀ + (K⁻¹ξ).fst) − b y₀`: `B 0 = 0`, `B ∘ P_j = B`, `ξ j = (K⁻¹ξ).snd`, and the chart norm of `B`
on `B(0, s)` is at most `2M` when `‖y₀‖ + s ≤ r`; also `|b y₀| ≤ M ‖y₀‖`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- The recentred graph function in the coordinate frame `K`:
`B ξ = b (y₀ + (K⁻¹ ξ).fst) − b y₀`. -/
noncomputable def gt836V10FrameGraph {n : ℕ}
    (K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y₀ : EuclideanSpace ℝ (Fin (n - 1)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  b (y₀ + (K.symm ξ).fst) - b y₀

section
variable {n : ℕ}
  (K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

theorem gt836V10FrameGraph_zero (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) : gt836V10FrameGraph K b y₀ 0 = 0 := by
  simp [gt836V10FrameGraph]

theorem gt836V10Frame_eta (ξ : EuclideanSpace ℝ (Fin n)) :
    K (WithLp.toLp 2 ((K.symm ξ).fst, (K.symm ξ).snd)) = ξ :=
  K.apply_symm_apply ξ

theorem gt836V10FrameGraph_proj (j : Fin n)
    (hP : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      (WithLp.toLp 2 (fun i => if i = j then 0 else K (WithLp.toLp 2 (y, t)) i) :
          EuclideanSpace ℝ (Fin n)) = K (WithLp.toLp 2 (y, 0)))
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y₀ : EuclideanSpace ℝ (Fin (n - 1)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    gt836V10FrameGraph K b y₀ (WithLp.toLp 2 (fun i => if i = j then 0 else ξ i)) =
      gt836V10FrameGraph K b y₀ ξ := by
  have h1 := hP (K.symm ξ).fst (K.symm ξ).snd
  rw [gt836V10Frame_eta] at h1
  simp only [gt836V10FrameGraph, h1, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst]

theorem gt836V10Frame_coord (j : Fin n)
    (hj : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (ξ : EuclideanSpace ℝ (Fin n)) : ξ j = (K.symm ξ).snd := by
  have h := hj (K.symm ξ).fst (K.symm ξ).snd
  rwa [gt836V10Frame_eta] at h

/-- `|b y₀| ≤ M ‖y₀‖` from `b 0 = 0` and the derivative bound. -/
theorem gt836_v10_frame_abs_le {m : ℕ} (r M : ℝ) (hM : 0 ≤ M) (β : ℝ≥0)
    (b : EuclideanSpace ℝ (Fin m) → ℝ) (hb0 : b 0 = 0)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbM : section3SupNorm (Metric.ball 0 r) b + section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
      section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (hy₀ : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) :
    |b y₀| ≤ M * ‖y₀‖ := by
  have hDb : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r, ‖fderiv ℝ b y‖ ≤ M :=
    (section3SupNorm_le_iff _ _ M hM).1 (le_trans (le_trans le_add_self le_self_add) hbM)
  have hbd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r, DifferentiableAt ℝ b y :=
    fun y hy => (hbC.differentiableOn one_ne_zero y hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hy₀)
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin m)) r).norm_image_sub_le_of_norm_fderiv_le
    hbd hDb h0 hy₀
  rwa [hb0, sub_zero, sub_zero, Real.norm_eq_abs] at this

/-- The first frame coordinate `ξ ↦ (K⁻¹ ξ).fst` as a continuous linear map of norm `≤ 1`. -/
noncomputable def gt836V10FrameFst :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    ((K.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))

theorem gt836V10FrameFst_apply (ξ : EuclideanSpace ℝ (Fin n)) :
    gt836V10FrameFst K ξ = (K.symm ξ).fst := rfl

theorem gt836V10FrameFst_norm_le : ‖gt836V10FrameFst K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [gt836V10FrameFst_apply, one_mul]
    exact (WithLp.norm_fst_le (x := K.symm ξ)).trans (le_of_eq (K.symm.norm_map ξ))

/-- The recentred graph function is `C¹` on `B(0, s)` with the chart norm `≤ 2M` there, when
`‖y₀‖ + s ≤ r`. -/
theorem gt836_v10_frame_graph_norm (β : ℝ≥0) (r M s : ℝ) (hM : 0 ≤ M) (hs : 0 < s)
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbM : section3SupNorm (Metric.ball 0 r) b + section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
      section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (hy₀ : ‖y₀‖ + s ≤ r) :
    ContDiffOn ℝ 1 (gt836V10FrameGraph K b y₀) (Metric.ball 0 s) ∧
    ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        ENNReal.ofReal |gt836V10FrameGraph K b y₀ x|) +
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        ENNReal.ofReal ‖fderiv ℝ (gt836V10FrameGraph K b y₀) x‖) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s =>
        fderiv ℝ (gt836V10FrameGraph K b y₀) x) ≤ ENNReal.ofReal (2 * M)) := by
  set ℓ := gt836V10FrameFst K with hℓdef
  have hℓ : ∀ ξ, ℓ ξ = (K.symm ξ).fst := fun ξ => rfl
  have hℓn : ‖ℓ‖ ≤ 1 := gt836V10FrameFst_norm_le K
  have hz : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      y₀ + ℓ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ ⊢
    calc ‖y₀ + ℓ ξ‖ ≤ ‖y₀‖ + ‖ℓ ξ‖ := norm_add_le _ _
      _ ≤ ‖y₀‖ + ‖ξ‖ := by
          gcongr
          exact (ℓ.le_opNorm ξ).trans (by nlinarith [norm_nonneg ξ])
      _ < r := by linarith
  have hbd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, DifferentiableAt ℝ b z :=
    fun z hz => (hbC.differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hderiv : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      fderiv ℝ (gt836V10FrameGraph K b y₀) ξ = (fderiv ℝ b (y₀ + ℓ ξ)).comp ℓ := by
    intro ξ hξ
    have h := ((hbd _ (hz ξ hξ)).hasFDerivAt.comp ξ (ℓ.hasFDerivAt.const_add y₀)).sub_const (b y₀)
    exact h.fderiv
  have hcomp : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ (gt836V10FrameGraph K b y₀) ξ‖ ≤ ‖fderiv ℝ b (y₀ + ℓ ξ)‖ := by
    intro ξ hξ
    rw [hderiv ξ hξ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [norm_nonneg (fderiv ℝ b (y₀ + ℓ ξ))])
  set S₀ := section3SupNorm (Metric.ball 0 r) b
  set S₁ := section3SupNorm (Metric.ball 0 r) (fderiv ℝ b)
  set H := section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b)
  have hy₀b : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    rw [mem_ball_zero_iff]; linarith
  have hsup : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ENNReal.ofReal |gt836V10FrameGraph K b y₀ x|) ≤ S₀ + S₀ := by
    refine iSup_le fun x => ?_
    have h1 : ENNReal.ofReal |b (y₀ + ℓ x)| ≤ S₀ := by
      have h : ENNReal.ofReal ‖b (y₀ + ℓ x)‖ ≤ S₀ :=
        le_iSup (fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          ENNReal.ofReal ‖b w‖) ⟨_, hz x.1 x.2⟩
      rwa [Real.norm_eq_abs] at h
    have h2 : ENNReal.ofReal |b y₀| ≤ S₀ := by
      have h : ENNReal.ofReal ‖b y₀‖ ≤ S₀ :=
        le_iSup (fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          ENNReal.ofReal ‖b w‖) ⟨_, hy₀b⟩
      rwa [Real.norm_eq_abs] at h
    show ENNReal.ofReal |b (y₀ + ℓ x) - b y₀| ≤ S₀ + S₀
    calc ENNReal.ofReal |b (y₀ + ℓ x) - b y₀|
        ≤ ENNReal.ofReal (|b (y₀ + ℓ x)| + |b y₀|) := ENNReal.ofReal_le_ofReal (by
          simpa only [Real.norm_eq_abs] using norm_sub_le (b (y₀ + ℓ x)) (b y₀))
      _ = ENNReal.ofReal |b (y₀ + ℓ x)| + ENNReal.ofReal |b y₀| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ S₀ + S₀ := add_le_add h1 h2
  have hder : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ENNReal.ofReal ‖fderiv ℝ (gt836V10FrameGraph K b y₀) x‖) ≤ S₁ := by
    refine iSup_le fun x => ?_
    exact (ENNReal.ofReal_le_ofReal (hcomp x.1 x.2)).trans
      (le_iSup (fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
        ENNReal.ofReal ‖fderiv ℝ b w‖) ⟨_, hz x.1 x.2⟩)
  have hhol : eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s =>
      fderiv ℝ (gt836V10FrameGraph K b y₀) x) ≤ H := by
    refine gt836_v10_frame_eHolderNorm_le β _
      (fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ b w)
      (fun x => ⟨y₀ + ℓ x.1, hz x.1 x.2⟩) ?_ ?_
    · intro x y
      dsimp only
      rw [edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm, hderiv x.1 x.2, hderiv y.1 y.2,
        ← ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_nonneg (fderiv ℝ b (y₀ + ℓ x) - fderiv ℝ b (y₀ + ℓ y))])
    · intro x y
      rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
      exact (ℓ.le_opNorm _).trans
        (by nlinarith [norm_nonneg ((x : EuclideanSpace ℝ (Fin n)) - y)])
  refine ⟨?_, ?_⟩
  · have : ContDiffOn ℝ 1 ((fun z => b z - b y₀) ∘ fun ξ => y₀ + ℓ ξ) (Metric.ball 0 s) :=
      (hbC.sub contDiffOn_const).comp (contDiff_const.add ℓ.contDiff).contDiffOn
        (fun ξ hξ => hz ξ hξ)
    exact this
  · calc _ ≤ (S₀ + S₀) + S₁ + H := add_le_add (add_le_add hsup hder) hhol
      _ ≤ (S₀ + S₁ + H) + (S₀ + S₁ + H) := by
          have h : (S₀ + S₀) + S₁ + H = (S₀ + S₁ + H) + S₀ := by ring
          rw [h]
          exact add_le_add le_rfl (le_trans le_self_add le_self_add)
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add hbM hbM
      _ = ENNReal.ofReal (2 * M) := by rw [← ENNReal.ofReal_add hM hM, two_mul]

end

end PaperFormalization.Internal

end
