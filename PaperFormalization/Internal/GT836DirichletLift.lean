module

public import PaperFormalization.Internal.GT836DirichletTrace
public import PaperFormalization.Internal.GT836DirichletChartPackage
public import PaperFormalization.Internal.GT836DirichletHalfBall
public import PaperFormalization.Internal.GT836TraceChartPullback
public import PaperFormalization.Internal.CompactSmoothCutoff

/-! # Outer Dirichlet estimate, Step 1 (chart form): pullback, lift of the boundary datum, zero trace

For the anisotropic chart `Ψ = chart a Q K b s M` (`4 (M + 1) s = r`): the pullback `U = u ∘ Ψ` in
`H¹(W*)`, a `C¹` compactly supported lift `Ê` with `Ê = F ∘ Ψ` and `∇Ê = DΨᵀ ∇F ∘ Ψ` on
`closure W*`, its `H¹` realization `Eh`, and `zeroOnFlat j W* (U − Eh)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

open PaperFormalization.Sobolev

/-- Pullback of `u` through the chart onto the half ball (Step 1, part a). -/
theorem step1_pullback {n : ℕ} (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (W H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t))
    (u : ↥(h1_subspace W)) :
    ∃ U : ↥(h1_subspace H),
      (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))]
        (fun z => (u.val.fst : E n → ℝ) (chart a Q K b s M z)) ∧
      (U.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))]
        (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
          ((u.val.snd : E n → E n) (chart a Q K b s M z))) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hs3 : s * 3 ≤ r := by rw [← hsr]; nlinarith
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hmp := chart_maps j K hK W H hH a Q b hs hM hsr hbabs hgraph
  have hH3 : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 :=
    (hH ▸ Set.sep_subset _ _ : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 2).trans
      (Metric.ball_subset_ball (by norm_num))
  exact pullback_h1 W H (chart a Q K b s M) (chartInv a Q K b s M)
    {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} (isOpen_U0 a Q r)
    (fun z hz => chart_mem_U0 a Q K b hs hs3 (hH3 hz)) hmp.1
    (fun z _ => chartInv_chart a Q K b hs.ne' hM1 z)
    (fun x _ => chart_chartInv a Q K b hs.ne' hM1 x) (hpk.1.mono hH3)
    (chartInv_contDiffOn a Q K b hbC) _ (fun z hz => hpk.2.1 z (hH3 hz)) hpk.2.2.2 u

/-- The cut-off lift `Ê = η · (F ∘ Ψ)` of the boundary datum (Step 1, part b). -/
theorem step1_lift {n : ℕ} (j : Fin n)
    (H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (Ψ : E n → E n) (hΨ : ContDiffOn ℝ 1 Ψ (Metric.ball 0 3))
    (F : E n → ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ Ê : E n → ℝ, ContDiff ℝ 1 Ê ∧ HasCompactSupport Ê ∧
      (∀ z ∈ closure (H : Set (E n)), Ê z = F (Ψ z)) ∧
      (∀ z ∈ closure (H : Set (E n)), gradient Ê z =
        (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) (gradient F (Ψ z))) := by
  have hclH : closure (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := hH ▸ closure_halfBall_subset j
  have hHb : Bornology.IsBounded (H : Set (E n)) :=
    Metric.isBounded_ball.subset (hH ▸ Set.sep_subset _ _ : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 2)
  have hη := exists_contDiff_compact_cutoff_of_isCompact
    (U := ⟨Metric.ball (0 : E n) 3, Metric.isOpen_ball⟩) hHb.isCompact_closure hclH
  have hcut := GT836TraceChart.cutoff_comp Metric.isOpen_ball hclH hΨ hη.choose_spec.1
    hη.choose_spec.2.1 hη.choose_spec.2.2.1 hη.choose_spec.2.2.2.1 hF
  exact ⟨_, hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2⟩

/-- Step 1 (chart form): the pullback `U = u ∘ Ψ`, a `C¹` compactly supported lift `Ê` of the
boundary datum with `Ê = F ∘ Ψ` on `closure W*` and its `H¹` realization `Eh`, with `U − Eh`
satisfying the zero-trace clause of `gt_core` on the flat portion `T*`. -/
theorem step1_chart {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (W H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t))
    (u : ↥(h1_subspace W)) (F : E n → ℝ) (hF : ContDiff ℝ 1 F)
    (htr : (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (W : Set (E n)) ∩ Metric.ball a r)] F) :
    ∃ U : ↥(h1_subspace H),
      (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))]
        (fun z => (u.val.fst : E n → ℝ) (chart a Q K b s M z)) ∧
      (U.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))]
        (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
          ((u.val.snd : E n → E n) (chart a Q K b s M z))) ∧
    ∃ Ê : E n → ℝ, ContDiff ℝ 1 Ê ∧ HasCompactSupport Ê ∧
      (∀ z ∈ closure (H : Set (E n)), Ê z = F (chart a Q K b s M z)) ∧
      (∀ z ∈ closure (H : Set (E n)), gradient Ê z =
        (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
          (gradient F (chart a Q K b s M z))) ∧
    ∃ Eh : ↥(h1_subspace H),
      (Eh.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))] Ê ∧
      (Eh.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))] gradient Ê ∧
      zeroOnFlat j H (((U - Eh : ↥(h1_subspace H)).val.fst : E n → ℝ)) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hs3 : s * 3 ≤ r := by rw [← hsr]; nlinarith
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hmp := chart_maps j K hK W H hH a Q b hs hM hsr hbabs hgraph
  have hH2 : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 2 := hH ▸ Set.sep_subset _ _
  have hHb : Bornology.IsBounded (H : Set (E n)) := Metric.isBounded_ball.subset hH2
  have hHL : Geometry.has_lipschitz_boundary H := halfBall_has_lipschitz_boundary j K hK H hH
  have hL : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hTfr : {x ∈ Metric.ball (0 : E n) 2 | x j = 0} ⊆ frontier (H : Set (E n)) :=
    hH ▸ flat_subset_frontier j
  have hp := step1_pullback j K hK W H hH a Q b hs hM hsr hbC hbL hbabs hgraph u
  have hl := step1_lift j H hH (chart a Q K b s M) hpk.1 F hF
  have he := GT836TraceChart.exists_h1_of_contDiff H hl.choose_spec.1 hl.choose_spec.2.1
  have hz := zeroOnFlat_of_trace hn j W H hH hWb hWL hHb hHL (chart a Q K b s M)
    (chartInv a Q K b s M) (2 * s * (M + 1) + 3 / s) hL hpk.1 hpk.2.1
    (fun z _ => chartInv_chart a Q K b hs.ne' hM1 z) hpk.2.2.1 hmp.1
    (frontier (W : Set (E n)) ∩ Metric.ball a r) (fun x hx => (hmp.2 hx).1) hmp.2 u F htr
    hp.choose hp.choose_spec.1 hl.choose hl.choose_spec.1 hl.choose_spec.2.1
    (fun z hz => hl.choose_spec.2.2.1 z (frontier_subset_closure (hTfr hz)))
    he.choose he.choose_spec.1
  exact ⟨hp.choose, hp.choose_spec.1, hp.choose_spec.2, hl.choose, hl.choose_spec.1,
    hl.choose_spec.2.1, hl.choose_spec.2.2.1, hl.choose_spec.2.2.2, he.choose, he.choose_spec.1,
    he.choose_spec.2, hz⟩

end PaperFormalization.Internal.GT836V11

end
