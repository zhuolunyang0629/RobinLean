module

public import PaperFormalization.Internal.GT836FlatEstimateNorm
public import PaperFormalization.Internal.Section2NormComparison
public import PaperFormalization.Internal.GT836InteriorHelpers

/-! # Flat estimate helper: restoring the lift and the final constant -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Restoring the lift: `V = v + w` on the upper half ball of radius `s/8`, with the final bound. -/
theorem gt836_v10b_finish {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (β : ℝ≥0) {s : ℝ} (hs : 0 < s)
    {CG C₁ c₂ N : ℝ} (hCG : 0 < CG) (hC₁ : 0 < C₁) (hc₂ : 0 ≤ c₂) (hN : 0 ≤ N)
    (Hs : Set (EuclideanSpace ℝ (Fin n)))
    (hHs : Hs = {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | 0 < y j})
    (U Ut w v : EuclideanSpace ℝ (Fin n) → ℝ)
    (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hUtae : Ut =ᵐ[volume.restrict Hs] U)
    (hUtb : ∀ x, ENNReal.ofReal |Ut x| ≤ eLpNorm U ⊤ (volume.restrict Hs))
    (hw : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), DifferentiableAt ℝ w x)
    (hwC : ContDiffOn ℝ 1 w (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2)))
    (hwn : Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
      ⟨w, hw⟩ ≤ ENNReal.ofReal (C₁ * N))
    (hwsup : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), |w x| ≤ C₁ * N)
    (hvae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)))]
      (fun x => Ut (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) -
        w (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)))))
    (hvC : ContDiffOn ℝ 1 v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8))))
    (hvder : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)),
      HasFDerivAt v (innerSL ℝ (Dv x)) x)
    (hjet : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8), ENNReal.ofReal |v x|) +
        (⨆ i : Fin n, ⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8),
          ENNReal.ofReal |Dv x i|) +
        (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) =>
          Dv x i)) ≤
      ENNReal.ofReal CG *
        ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)), ENNReal.ofReal
            |Ut (if 0 ≤ x.1 j then x.1 else
              (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) :
                EuclideanSpace ℝ (Fin n))) -
              w (if 0 ≤ x.1 j then x.1 else
              (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) :
                EuclideanSpace ℝ (Fin n)))|) +
          ENNReal.ofReal (c₂ * N))) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ)
      (hV : ∀ x ∈ {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j},
        DifferentiableAt ℝ V x),
      ContDiffOn ℝ 1 V {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j} ∧
      V =ᵐ[volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j}] U ∧
      Section2.section2C1BetaNorm β
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j} ⟨V, hV⟩ ≤
        ENNReal.ofReal (Real.sqrt n * CG * (1 + C₁ + c₂) + C₁ + 1) *
          (eLpNorm U ⊤ (volume.restrict Hs) + ENNReal.ofReal N) := by
  set H8 : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) | 0 < y j} with hH8
  have hcj : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
  have hb8 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) ⊆ Metric.ball 0 (2 * (s / 8)) :=
    Metric.ball_subset_ball (by linarith)
  have hb8w : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) ⊆ Metric.ball 0 (s / 2) :=
    Metric.ball_subset_ball (by linarith)
  have hH8b : H8 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) := fun x hx => hx.1
  have hvd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8), DifferentiableAt ℝ v x :=
    fun x hx => (hvder x (hb8 hx)).differentiableAt
  have hwd : ∀ x ∈ H8, DifferentiableAt ℝ w x := fun x hx => hw x (hb8w (hH8b hx))
  have hvd8 : ∀ x ∈ H8, DifferentiableAt ℝ v x := fun x hx => hvd x (hH8b hx)
  have hV : ∀ x ∈ H8, DifferentiableAt ℝ (fun y => v y + w y) x :=
    fun x hx => (hvd8 x hx).add (hwd x hx)
  refine ⟨fun y => v y + w y, hV,
    (hvC.mono (hH8b.trans hb8)).add (hwC.mono (hH8b.trans hb8w)), ?_, ?_⟩
  · have hH8m : MeasurableSet H8 :=
      Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hcj).measurableSet
    have hH8Hs : H8 ⊆ Hs := by
      intro x hx
      rw [hHs]
      exact ⟨Metric.ball_subset_ball (by linarith) hx.1, hx.2⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset (hH8b.trans hb8) hvae
    have h2 := ae_restrict_of_ae_restrict_of_subset hH8Hs hUtae
    filter_upwards [h1, h2, ae_restrict_mem hH8m] with x hx1 hx2 hx3
    have hfx := gt836_v10b_fold_of_pos j x hx3.2
    simp only [hfx] at hx1
    show v x + w x = U x
    rw [hx1, ← hx2]
    ring
  · have hpd (i : Fin n) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8)) :
        (fderiv ℝ v x) (PiLp.single 2 i (1 : ℝ)) = Dv x i := by
      rw [(hvder x (hb8 x.2)).fderiv, innerSL_apply_apply,
        show (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
          EuclideanSpace.basisFun (Fin n) ℝ i by simp [EuclideanSpace.basisFun_apply]]
      exact EuclideanSpace.inner_basisFun_real (Fin n) (Dv x) i
    have hgt : Holder.gt_c1_alpha_norm (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8)) β
        ⟨v, hvd⟩ =
        (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8), ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8),
            ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8) =>
            Dv x i)) := by
      unfold Holder.gt_c1_alpha_norm
      simp only [hpd]
    have hue_sup : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)), ENNReal.ofReal
        |Ut (if 0 ≤ x.1 j then x.1 else
              (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) :
                EuclideanSpace ℝ (Fin n))) -
              w (if 0 ≤ x.1 j then x.1 else
              (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) :
                EuclideanSpace ℝ (Fin n)))|) ≤
        eLpNorm U ⊤ (volume.restrict Hs) + ENNReal.ofReal (C₁ * N) := by
      refine iSup_le fun x => ?_
      have hfx : (if 0 ≤ x.1 j then x.1 else
          (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n))) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) := by
        have hx := x.2
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢
        exact (gt836_v10b_fold_norm_le j x.1).trans_lt (hx.trans_le (by linarith))
      calc ENNReal.ofReal |Ut _ - w _| ≤ ENNReal.ofReal (|Ut _| + |w _|) :=
            ENNReal.ofReal_le_ofReal (abs_sub _ _)
        _ = ENNReal.ofReal |Ut _| + ENNReal.ofReal |w _| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := add_le_add (hUtb _) (ENNReal.ofReal_le_ofReal (hwsup _ hfx))
    calc Section2.section2C1BetaNorm β H8 ⟨fun y => v y + w y, hV⟩
        ≤ Section2.section2C1BetaNorm β H8 ⟨v, hvd8⟩ + Section2.section2C1BetaNorm β H8 ⟨w, hwd⟩ :=
          gt836_v10b_section2C1BetaNorm_add_le β v w hvd8 hwd hV
      _ ≤ Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 8))
            ⟨v, hvd⟩ +
          Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
            ⟨w, hw⟩ :=
          add_le_add (gt836_v10b_section2C1BetaNorm_mono β hH8b v hvd8 hvd)
            (gt836_v10b_section2C1BetaNorm_mono β (hH8b.trans hb8w) w hwd hw)
      _ ≤ ENNReal.ofReal (Real.sqrt n) * (ENNReal.ofReal CG *
            ((eLpNorm U ⊤ (volume.restrict Hs) + ENNReal.ofReal (C₁ * N)) +
              ENNReal.ofReal (c₂ * N))) + ENNReal.ofReal (C₁ * N) := by
        refine add_le_add ?_ hwn
        refine (section2_gt_norm_comparison n (by omega) β _ ⟨v, hvd⟩).2.trans ?_
        rw [hgt]
        exact gt836_v10b_mul_le_mul_left (hjet.trans (gt836_v10b_mul_le_mul_left (add_le_add hue_sup le_rfl) _)) _
      _ ≤ _ := gt836_v10b_final_arith _ (Real.sqrt_nonneg _) hCG.le hC₁.le hc₂ hN

end PaperFormalization.Internal

end
