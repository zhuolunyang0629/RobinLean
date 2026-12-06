module

public import PaperFormalization.Internal.Section7MainStatementsPkg
public import PaperFormalization.Internal.Section7MainSetup7Vert
public import PaperFormalization.Internal.Section7MainSetup7Arith
public import PaperFormalization.Internal.Section5MainStepWFibre
public import PaperFormalization.Internal.Section5UHReducedPointwise
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsRestrict
public import PaperFormalization.Internal.Section4BoundsGeometry

/-! # Theorem 1.2, setup step: the reduced equation on `ball 0 (3/16)` with (FG_bound_2)

From the setup core package `t7_l56_package` (μ = 1, R₀ = 1/2, a = 0) for the unit configuration, the gradient
bound `|∇V| ≤ K_g K (ε+|t|²)^{-1/2}` (Theorem 3.1, `section5_tg_grad_start`) and the vertical bound
`|∂ₙV| ≤ C_v K` on radius `3R₀/8 = 3/16` (GT 8.11, `section5_vertical_derivative_bound`): restrict the reduced
equation to `ball 0 (3/16)`, identify the reduced function with the fibre average of `V ∘ X`, and bound
`‖F‖ ≤ C|t|(ε+|t|²)`, `|G + γ⁻¹⟨s,t⟩| ≤ C(ε+|t|²) + C|t|^{1+β}` (`G = G̃₁ + G̃₂`; `|e| ≤ |t|⁴`, `δ ≤ ε + 2|t|²`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_setup7_reduced {n : ℕ} (hn : 2 ≤ n) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hε64 : ε < 1 / 64) (β : ℝ≥0) (K Kg Cv C : ℝ) (hK : 0 ≤ K) (hKg : 1 ≤ Kg) (hCv : 0 < Cv)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hCdef : C = 1 + K + K * (Cv * K + (1 + M 0 + 2 * M 1) * Kg * K + Kg * K + 1))
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)) (hh : t7_graphs n (1 / 2) h)
    (hgeom : Section3.section3_graph_geometry (1 / 2) c₁ c₂ (fun i => (h i).val))
    (hnorm : ∀ i, Section4.section4C2HolderNorm (1 / 2) (h i) = ENNReal.ofReal (M i))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2))
    (w : ↥(Sobolev.h1_subspace W)) (Vc : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVc : ContDiffOn ℝ 1 Vc (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVcw : Vc =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVcK : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |Vc x| ≤ K)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2 / 2),
      ‖fderiv ℝ Vc x‖ ≤ Kg * K * (ε + ‖(Q (x - 0)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    (hvert : ∀ x ∈ Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (3 * (1 / 2) / 8),
      |fderiv ℝ Vc x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ Cv * K)
    (s : EuclideanSpace ℝ (Fin (n - 1)))
    (hpkg : t7_l56_package n hn (1 / 2) 1 γ ε β K zero_lt_one hγ hε 0 Q h W w s) :
    ∃ (vb : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16),
        Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
      (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
      (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16))]
        (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε,
          Vc (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z))))) ∧
      section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16),
        Metric.isOpen_ball⟩ ε 1 γ hε zero_lt_one hγ vb F G ∧
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16)),
        ‖F t‖ ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) ∧
        |G t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + (β : ℝ)) := by
  obtain ⟨Y, hY, DV, -, hDVm, hDVw, vbar, F, G₁, G₂, -, -, -, hred, hpt⟩ := hpkg
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hW' : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorW 0 Q ε (1 / 2) h := hW
  have hY' : (Y : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorY Q ε (1 / 2) := hY
  have hDVw' : Sobolev.has_weak_gradient_on Y
      (fun y => w.val.fst (section4FlatteningAnchorX ε h 0 Q y)) DV := hDVw
  have hFib := section5_stepw_fibre_facts hn hε hR hc₁ hc₂ h hgeom 0 Q W Y hW' hY' w Vc hVc hVcw
    (fun x hx => (hVcK x hx).trans (le_mul_of_one_le_left hK hKg)) hgrad DV hDVw'
  have hVert := section7_setup7_vertical_fibre hn hε hR hc₁ hc₂ h hgeom 0 Q W Y hW' hY' w Vc hVc
    hVcw hvert DV hDVw'
  have hdae := section5_rd_dd_aesm Q (1 / 2) ε DV (by rw [← hY]; exact hDVm.aestronglyMeasurable)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  obtain ⟨vb, hvb, hvbred⟩ := section5_reduced_solution_restrict_ball (n - 1) (1 / 2) (3 / 16) ε γ
    (by norm_num) hε hγ vbar F _ hred
  refine ⟨vb, F, fun t => G₁ t + G₂ t, ?_, hvbred, ?_⟩
  · filter_upwards [hvb, ae_restrict_of_ae_restrict_of_subset hsub hpt,
      ae_restrict_of_ae_restrict_of_subset hsub hFib, ae_restrict_mem measurableSet_ball]
      with t h1 h2 h3 h4
    have h2' : vbar.val.fst t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε,
        w.val.fst (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z)))) :=
      h2.2.2.2.1
    rw [h1, h2']
    congr 1
    refine integral_congr_ae ((h3 ?_).mono fun z hz => hz.1)
    have := mem_ball_zero_iff.1 h4
    linarith
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpt,
      ae_restrict_of_ae_restrict_of_subset hsub hFib, ae_restrict_of_ae_restrict_of_subset hsub hVert,
      ae_restrict_of_ae_restrict_of_subset hsub hdae, ae_restrict_mem measurableSet_ball]
      with t hp hf hv hd ht
    have htn : ‖t‖ < 3 / 16 := mem_ball_zero_iff.1 ht
    have ht2 : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2) := hsub ht
    have hf' := hf (by linarith)
    have hv' := hv (by linarith)
    have h0t : (h 0).val t = t7hgr ‖t‖ := (hh 0 t ht2).trans (ite_eq_left rfl)
    have h1t : (h 1).val t = -t7hgr ‖t‖ := (hh 1 t ht2).trans (ite_eq_right (by decide))
    obtain ⟨hη0, hη, he⟩ := section7_setup7_hgr_bounds (norm_nonneg t) (by linarith)
    have hδ : |ε + (h 0).val t - (h 1).val t| = ε + 2 * t7hgr ‖t‖ := by
      rw [h0t, h1t, abs_of_nonneg (by linarith)]
      ring
    have hder : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i := fun i =>
      (section4_c2_graph_deriv_norm_bounds (1 / 2) (h i) (M i) (hM i) (hnorm i)
        (hgeom.1 i).2.1 ht2).2
    have hq0 : 0 ≤ (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hdbd : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd| ≤
          (ε + 2 * t7hgr ‖t‖) / (2 * ε) * (Cv * K) :=
      hv'.mono fun z hz => by rw [hδ] at hz; exact hz
    have havg := section5_rd_avg_le hε (fun z => |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|)
      (hdbd.mono fun z hz => by rw [Real.norm_eq_abs, abs_abs]; exact hz)
    have havg0 : 0 ≤ (2 * ε)⁻¹ *
        ∫ z in Set.Ioo (-ε) ε, |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd| :=
      mul_nonneg (by positivity) (integral_nonneg fun z => abs_nonneg _)
    have havg' : (2 * ε)⁻¹ *
        ∫ z in Set.Ioo (-ε) ε, |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd| ≤
        (ε + 2 * t7hgr ‖t‖) / (2 * ε) * (Cv * K) := by
      rw [smul_eq_mul, Real.norm_eq_abs] at havg
      exact (le_abs_self _).trans havg
    have hsnd : ‖vbar.val.snd t‖ ≤
        (1 + M 0 + 2 * M 1) * (Kg * K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
      have e : vbar.val.snd t = (2 * ε)⁻¹ •
          ∫ z in Set.Ioo (-ε) ε, (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst := hp.2.2.2.2.1
      rw [e]
      refine section5_rd_avg_le hε _ (hf'.mono fun z hz => hz.2.2.2.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by linarith) hK) hq0)
      linarith [hder 0, hder 1]
    have hfst : |vbar.val.fst t| ≤ Kg * K := by
      have e : vbar.val.fst t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε,
          w.val.fst (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z)))) :=
        hp.2.2.2.1
      have := section5_rd_avg_le hε
        (fun z => w.val.fst (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z)))))
        (hf'.mono fun z hz => (Real.norm_eq_abs _).trans_le hz.2.1)
      rw [e]
      rwa [smul_eq_mul, Real.norm_eq_abs] at this
    have hess := section5_rd_essSup_le _ hd hdbd
    have hFr : ‖F t‖ ≤ K * (ε * ‖t‖ * ((2 * ε)⁻¹ *
        ∫ z in Set.Ioo (-ε) ε, |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|) +
        |(h 0).val t - (h 1).val t - 1 * ‖t‖ ^ 2| * ‖vbar.val.snd t‖) :=
      section5_rd_real_of_ofReal_F hK (mul_nonneg hε.le (norm_nonneg _)) havg0 (abs_nonneg _)
        (norm_nonneg _) hp.2.2.2.2.2.1
    have hGr : |G₁ t| ≤ K * (ε * ((ε + 2 * t7hgr ‖t‖) / (2 * ε) * (Cv * K)) +
        ‖t‖ ^ 2 * |vbar.val.fst t| + ‖t‖ ^ 2) :=
      section7_setup7_real_of_ofReal_G hK hε.le
        (mul_nonneg (div_nonneg (by linarith) (by linarith)) (mul_nonneg hCv.le hK))
        (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (sq_nonneg _) _ hess hp.2.2.2.2.2.2.1
    have he' : |(h 0).val t - (h 1).val t - 1 * ‖t‖ ^ 2| ≤ ‖t‖ ^ 4 := by
      rw [h0t, h1t, show t7hgr ‖t‖ - -t7hgr ‖t‖ - 1 * ‖t‖ ^ 2 = 2 * t7hgr ‖t‖ - ‖t‖ ^ 2 by ring]
      exact he
    have key := section7_setup7_pointwise hε (norm_nonneg t) hK hKg hCv
      (by linarith [hM 0, hM 1] : (0 : ℝ) ≤ 1 + M 0 + 2 * M 1) hη he'
      (section7_setup7_rq hε (norm_nonneg t)) havg' (norm_nonneg _) hsnd hFr hfst hGr
      hp.2.2.2.2.2.2.2
    rw [hCdef]
    exact key

end PaperFormalization.Internal

end
