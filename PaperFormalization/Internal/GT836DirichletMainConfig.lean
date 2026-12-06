module

public import PaperFormalization.Internal.GT836DirichletMainGT
public import PaperFormalization.Internal.GT836DirichletMainComp
public import PaperFormalization.Internal.GT836DirichletLift
public import PaperFormalization.Internal.GT836DirichletStep2

/-! # Outer Dirichlet estimate, final assembly: one boundary configuration

`main_config`: for one configuration `(W, a, Q, b, u, F)` of the outer Dirichlet estimate, given the Step 1 objects
(`U = u ∘ Ψ`, the lift `Ê` of `F`, its realization `Eh`, and the zero-trace clause of `U − Eh`), the
representative `v = V ∘ χ + F` on `S = W ∩ B(a, r/(8(M+1)))` is `C¹`, equals `u` a.e., and satisfies the
outer Dirichlet estimate with the constant `c₁ (n+1) C_GT (2 + dataConst) + 2`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- The outer Dirichlet estimate for one configuration, from the Step 1 objects. -/
theorem main_config (hGT : GT836V12.gt836_variable_statement) {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (lam K' : ℝ) (hlam : 0 < lam) (hK' : 0 < K')
    (W H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r) (hs3 : s * 3 ≤ r)
    (hrs : r / (8 * (M + 1)) = s / 2)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (hlamd : lam = 1 / ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n) /
      (2 * s * (M + 1) + 3 / s) ^ 2)
    (hK'd : K' = (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * s * (M + 1) + 3 / s) ^ 2) +
        (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * (2 * s * (M + 1) + 3 / s) *
            ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))))
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t))
    (u : ↥(Sobolev.h1_subspace W)) (F : E n → ℝ) (hF : ContDiff ℝ 1 F)
    (hNF : Section2.section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ < ⊤)
    (hweak : ∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (E n)) ∩ Metric.ball a r →
      (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) = 0)
    (U Eh : ↥(Sobolev.h1_subspace H))
    (hU1 : (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))]
      (fun z => (u.val.fst : E n → ℝ) (chart a Q K b s M z)))
    (hU2 : (U.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))]
      (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
        ((u.val.snd : E n → E n) (chart a Q K b s M z))))
    (Ê : E n → ℝ) (hÊC : ContDiff ℝ 1 Ê)
    (hÊval : ∀ z ∈ closure (H : Set (E n)), Ê z = F (chart a Q K b s M z))
    (hÊgrad : ∀ z ∈ closure (H : Set (E n)), gradient Ê z =
      (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
        (gradient F (chart a Q K b s M z)))
    (hEh1 : (Eh.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))] Ê)
    (hEh2 : (Eh.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))] gradient Ê)
    (hz : zeroOnFlat j H (((U - Eh : ↥(Sobolev.h1_subspace H)).val.fst : E n → ℝ))) :
    ∃ (v : E n → ℝ) (hv : ∀ x ∈ (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))),
        DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v ((W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1)))) ∧
      v =ᵐ[volume.restrict ((W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))))]
        (u.val.fst : E n → ℝ) ∧
      Section2.section2C1BetaNorm β ((W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))))
          ⟨v, hv⟩ ≤
        ENNReal.ofReal ((1 + 3 / s + (3 / s) ^ (1 + (β : ℝ)) +
            (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ)))) * (n + 1) *
            (step4_gt hGT n hn j β hβ0 hβ1 lam K' hlam hK').choose *
            (1 + 1 + dataConst n β s M) + 1 + 1) *
          (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (E n)) ∩ Metric.ball a r)) +
            Section2.section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩) := by
  have hd : ∀ x ∈ (Set.univ : Set (E n)), DifferentiableAt ℝ F x := fun x _ =>
    hF.differentiable_one x
  have hgb := gradient_bounds_of_c1beta β F hd hNF
  have hFabs := main_abs_le_c1beta β F hd hNF
  have hNFr0 : 0 ≤ (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal :=
    ENNReal.toReal_nonneg
  have hH3 : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := fun x hx => by
    rw [hH] at hx
    exact Metric.ball_subset_ball (by norm_num) hx.1
  have hM1 : M + 1 ≠ 0 := by linarith
  have hg := main_gt hGT hn j K β hβ0 hβ1 lam K' hlam hK' H hH a Q b hs hM hs3 hbC hbL hHol
    hlamd hK'd F hNFr0 hgb.1 hgb.2 (U - Eh) Ê hÊC hÊgrad hz
    (fun φ hφ hφc hφs => step2_chart j K hK W H hH a Q b hs hM hsr hbC hbL hbabs hgraph u hweak
      U Eh hU2 Ê hEh2 φ hφ hφc hφs)
  have hVs := hg.choose_spec.choose_spec
  -- the `L∞` bound of `U − Eh`
  have hmapsH : Set.MapsTo (chart a Q K b s M) (H : Set (E n))
      ((W : Set (E n)) ∩ Metric.ball a r) := fun z hz =>
    ⟨(chart_maps j K hK W H hH a Q b hs hM hsr hbabs hgraph).1 hz,
      (chart_bounds a Q K b hs hM hsr hbabs (by
        rw [hH] at hz
        exact mem_ball_zero_iff.1 hz.1)).2.2⟩
  have hχC := chartInv_contDiffOn a Q K b (s := s) (M := M) hbC
  have hχd : DifferentiableOn ℝ (chartInv a Q K b s M)
      (chart a Q K b s M '' (H : Set (E n))) :=
    (hχC.differentiableOn one_ne_zero).mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact chart_mem_U0 a Q K b hs hs3 (hH3 hz))
  have hÊb : ∀ z ∈ (H : Set (E n)),
      |Ê z| ≤ (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal := fun z hz => by
    rw [hÊval z (subset_closure hz)]
    exact hFabs _
  have hlinf := step4_linf W H (chart a Q K b s M) (chartInv a Q K b s M)
    (W.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet) hmapsH
    (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y) hχd u
    ((Lp.aestronglyMeasurable U.val.fst).congr hU1) U Eh hU1 Ê hEh1 hÊb
  -- the representative `v = V ∘ χ + F`
  have hSU : (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))) ⊆
      {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := fun x hx =>
    (main_S_facts K hK (W : Set (E n)) a Q b hs hM hsr hs3 hbabs hgraph hrs hx).1
  have hmapsS : Set.MapsTo (chartInv a Q K b s M)
      ((W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1)))) (H : Set (E n)) := fun x hx => by
    have h := (main_S_facts K hK (W : Set (E n)) a Q b hs hM hsr hs3 hbabs hgraph hrs hx).2
    rw [hH]
    exact ⟨Metric.ball_subset_ball (by norm_num) h.1, h.2⟩
  have hÊS : ∀ x ∈ (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))),
      Ê (chartInv a Q K b s M x) = F x := fun x hx => by
    rw [hÊval _ (subset_closure (hmapsS hx)), chart_chartInv a Q K b hs.ne' hM1 x]
  have hV : hg.choose =ᵐ[volume.restrict (H : Set (E n))]
      fun z => (u.val.fst : E n → ℝ) (chart a Q K b s M z) - Ê z := by
    have e : (U - Eh : ↥(Sobolev.h1_subspace H)).val.fst = U.val.fst - Eh.val.fst := rfl
    filter_upwards [hVs.1, Lp.coeFn_sub U.val.fst Eh.val.fst, hU1, hEh1] with z h0 h1 h2 h3
    rw [h0, e, h1, Pi.sub_apply, h2, h3]
  have hrep := step4_representative H (W.isOpen.inter Metric.isOpen_ball) (isOpen_U0 a Q r) hSU
    hχC hmapsS (fun x _ => chart_chartInv a Q K b hs.ne' hM1 x)
    (((chart_package a Q K b hs hM hs3 hbC hbL).1.differentiableOn one_ne_zero).mono hH3)
    hVs.2.1 hVs.2.2.1 hF hÊS hV
  have hv' : ∀ x ∈ (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))),
      DifferentiableAt ℝ (fun x => hg.choose (chartInv a Q K b s M x)) x := fun x hx =>
    (hVs.2.2.1 _ (hmapsS hx)).differentiableAt.comp x
      ((hχC.contDiffAt ((isOpen_U0 a Q r).mem_nhds (hSU hx))).differentiableAt one_ne_zero)
  have hc := main_c1beta j K hK β hβ0 (W : Set (E n)) (H : Set (E n)) hH a Q b hs hM hsr hs3 hrs
    hbC hbL hbabs hHol hgraph hg.choose hg.choose_spec.choose hVs.2.2.1 hv'
  have hadd := gt836_v10b_section2C1BetaNorm_add_le β
    (fun x => hg.choose (chartInv a Q K b s M x)) F hv' (fun x _ => hF.differentiable_one x)
    hrep.1
  have hmono := gt836_v10b_section2C1BetaNorm_mono β
    (subset_univ ((W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1))))) F
    (fun x _ => hF.differentiable_one x) hd
  refine ⟨fun x => hg.choose (chartInv a Q K b s M x) + F x, hrep.1, hrep.2.1, hrep.2.2, ?_⟩
  exact main_arith (main_c1_nonneg β hs hM)
    (step4_gt hGT n hn j β hβ0 hβ1 lam K' hlam hK').choose_spec.1.le
    (main_dataConst_nonneg n β hs hM) hNFr0 (ENNReal.ofReal_toReal hNF.ne).symm
    (hadd.trans (add_le_add le_rfl hmono)) hc hVs.2.2.2 hlinf

end PaperFormalization.Internal.GT836V11

end
