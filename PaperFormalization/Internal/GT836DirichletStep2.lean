module

public import PaperFormalization.Internal.GT836DirichletLift
public import PaperFormalization.Internal.GT836DirichletWeakDiff

/-! # Outer Dirichlet estimate, Step 2 (chart form) and a.e. invariance of the zero-trace clause

`step2_chart`: the gt_core weak equation on `W*` for `U − Eh` with `a = coeffA Ψ χ` and
`f_i = −Σₖ a_ik (∇Ê)_k`. `zeroOnFlat_congr_ae`: `zeroOnFlat` only depends on the a.e. class. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- Step 2 (chart form): the conormal identity on the half ball `W*` for `V = U − Eh` with
`A = coeffA Ψ χ` and data `f_i = −Σₖ A_ik (∇Ê)_k`, `Ψ = chart a Q K b s M`, `χ = chartInv a Q K b s M`. -/
theorem step2_chart {n : ℕ} (j : Fin n)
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
    (u : ↥(Sobolev.h1_subspace W))
    (hweak : ∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (E n)) ∩ Metric.ball a r →
      (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) = 0)
    (U Eh : ↥(Sobolev.h1_subspace H))
    (hU2 : (U.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))]
      (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
        ((u.val.snd : E n → E n) (chart a Q K b s M z))))
    (Ê : E n → ℝ)
    (hEh2 : (Eh.val.snd : E n → E n) =ᵐ[volume.restrict (H : Set (E n))] gradient Ê)
    (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (H : Set (E n))) :
    (∫ z, (∑ i, ∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z *
        ((U - Eh : ↥(Sobolev.h1_subspace H)).val.snd : E n → E n) z k *
        (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (H : Set (E n))) =
      ∫ z, (∑ i, (-∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z *
        gradient Ê z k) * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (H : Set (E n)) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hs3 : s * 3 ≤ r := by rw [← hsr]; nlinarith
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hmp := chart_maps j K hK W H hH a Q b hs hM hsr hbabs hgraph
  have hH2 : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 2 := hH ▸ Set.sep_subset _ _
  have hclH : closure (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := hH ▸ closure_halfBall_subset j
  have hHb : Bornology.IsBounded (H : Set (E n)) := Metric.isBounded_ball.subset hH2
  have hΨG : Set.MapsTo (chart a Q K b s M) (H : Set (E n))
      ((W : Set (E n)) ∩ Metric.ball a r) := fun z hz =>
    ⟨hmp.1 hz, Metric.mem_ball.2 (chart_bounds a Q K b hs hM hsr hbabs
      (mem_ball_zero_iff.1 (hH2 hz))).2.2⟩
  exact weak_eq_diff W H hHb (chart a Q K b s M) (chartInv a Q K b s M) (Metric.ball 0 3)
    {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} Metric.isOpen_ball
    (isOpen_U0 a Q r) hclH hpk.1 (chartInv_contDiffOn a Q K b hbC)
    (fun z hz => chart_mem_U0 a Q K b hs hs3 hz) (fun z _ => chartInv_chart a Q K b hs.ne' hM1 z)
    (fun x _ => chart_chartInv a Q K b hs.ne' hM1 x) (Metric.ball a r) hΨG u hweak U Eh hU2 Ê
    hEh2 φ hφ hφc hφs


/-- The zero-trace clause is invariant under a.e. modification on the half ball. -/
theorem zeroOnFlat_congr_ae {n : ℕ} (j : Fin n) (H : TopologicalSpace.Opens (E n))
    {u u' : E n → ℝ} (huu : u' =ᵐ[volume.restrict (H : Set (E n))] u)
    (hu : zeroOnFlat j H u) : zeroOnFlat j H u' := by
  intro ε hε
  have h := hu ε hε
  have hmax : (fun x => max (ε * u' x) 0) =ᵐ[volume.restrict (H : Set (E n))]
      (fun x => max (ε * u x) 0) := by
    filter_upwards [huu] with x hx
    rw [hx]
  refine ⟨h.choose, (has_weak_gradient_on_congr_ae hmax.symm EventuallyEq.rfl).mp h.choose_spec.1,
    h.choose_spec.2.1.ae_eq hmax.symm, h.choose_spec.2.2.1, h.choose_spec.2.2.2.choose,
    h.choose_spec.2.2.2.choose_spec.choose, h.choose_spec.2.2.2.choose_spec.choose_spec.1, ?_,
    h.choose_spec.2.2.2.choose_spec.choose_spec.2.2⟩
  have hc := h.choose_spec.2.2.2.choose_spec.choose_spec.2.1
  refine hc.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [hmax] with x hx
  rw [hx]

end PaperFormalization.Internal.GT836V11

end
