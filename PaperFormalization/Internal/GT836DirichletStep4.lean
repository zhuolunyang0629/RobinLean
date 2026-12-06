module

public import PaperFormalization.Internal.GT836DirichletCore
public import PaperFormalization.Internal.GT836DirichletStep2
public import PaperFormalization.Internal.GT836InteriorHelpers
public import PaperFormalization.Internal.GT836ConormalCoverAux
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Outer Dirichlet estimate, Step 4 (first part): GT application with truncation, and the `L∞` bound of `U − Eh`

`step4_gt`: `gt_core` applied to an `H¹(W*)` element with the zero-trace clause and the conormal identity,
after truncation at the essential bound (`gt836_truncation_rep`, `zeroOnFlat_congr_ae`), with the jet bound in
terms of `‖V0‖_{L∞(W*)}`. `step4_linf`: `‖U − Eh‖_∞ ≤ ‖u‖_{L∞(T)} + sup |Ê|`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- Step 4a (GT application with truncation): the GT 8.36 input on the half ball `W*`, applied to an
`H¹(W*)` element `V0` satisfying the zero-trace clause and the conormal identity, yields a `C¹`
representative with the jet bound in terms of `‖V0‖_∞` (instead of a pointwise supremum). -/
theorem step4_gt (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n) (j : Fin n)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (lam K' : ℝ) (hlam : 0 < lam) (hK' : 0 < K') :
    ∃ C : ℝ, 0 < C ∧
    ∀ (H : TopologicalSpace.Opens (E n)),
    (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} →
    ∀ (a : Fin n → Fin n → E n → ℝ) (f : Fin n → E n → ℝ) (V0 : ↥(Sobolev.h1_subspace H)),
    (∀ i k, ContinuousOn (a i k) (closure (H : Set (E n)))) →
    (∀ i k, (⨆ x : H, ENNReal.ofReal |a i k x|) +
        eHolderNorm β (fun x : H => a i k x) ≤ ENNReal.ofReal K') →
    (∀ x ∈ (H : Set (E n)), ∀ ξ : E n,
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, a i k x * ξ i * ξ k) →
    ContinuousOn (fun x : E n => (WithLp.toLp 2 (fun i => f i x) : E n))
      (closure (H : Set (E n))) →
    (⨆ x : H, ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : E n)‖) +
      eHolderNorm β (fun x : H => (WithLp.toLp 2 (fun i => f i x) : E n)) < ⊤ →
    zeroOnFlat j H (V0.val.fst : E n → ℝ) →
    (∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ (H : Set (E n)) →
      (∫ x, (∑ i, ∑ k, a i k x * (V0.val.snd : E n → E n) x k *
          (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (H : Set (E n))) =
        ∫ x, (∑ i, f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
          ∂volume.restrict (H : Set (E n))) →
    ∃ (v : E n → ℝ) (Dv : E n → E n),
      v =ᵐ[volume.restrict (H : Set (E n))] (V0.val.fst : E n → ℝ) ∧
      ContDiffOn ℝ 1 v (H : Set (E n)) ∧
      (∀ x ∈ (H : Set (E n)), HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j}, ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j},
            ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β
            (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => Dv x i)) ≤
        ENNReal.ofReal C *
          (eLpNorm (V0.val.fst : E n → ℝ) ∞ (volume.restrict (H : Set (E n))) +
            ((⨆ x : H, ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : E n)‖) +
              eHolderNorm β (fun x : H => (WithLp.toLp 2 (fun i => f i x) : E n)))) := by
  have hcore := gt_core hGT n hn j β hβ0 hβ1 lam K' hlam hK'
  refine ⟨hcore.choose, hcore.choose_spec.1, ?_⟩
  intro H hH a f V0 hac haK hell hfc hfK hz hweak
  have hC0 : ENNReal.ofReal hcore.choose ≠ 0 := (ENNReal.ofReal_pos.2 hcore.choose_spec.1).ne'
  have hwg : Sobolev.has_weak_gradient_on H (V0.val.fst : E n → ℝ) (V0.val.snd : E n → E n) :=
    V0.property
  by_cases htop : eLpNorm (V0.val.fst : E n → ℝ) ∞ (volume.restrict (H : Set (E n))) = ⊤
  · have h := hcore.choose_spec.2 H hH a f (V0.val.fst : E n → ℝ) (V0.val.snd : E n → E n) hac
      haK hell hfc hfK hwg (Lp.memLp _) (Lp.memLp _) hz hweak
    refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1, ?_⟩
    refine le_top.trans_eq ?_
    rw [htop, top_add, ENNReal.mul_top hC0]
  · have htr := gt836_truncation_rep (S := (H : Set (E n)))
      (Lp.aestronglyMeasurable V0.val.fst) htop 1
    have hw := htr.choose_spec.1
    have hwsup : (⨆ x : (H : Set (E n)), ENNReal.ofReal |htr.choose x|) ≤
        eLpNorm (V0.val.fst : E n → ℝ) ∞ (volume.restrict (H : Set (E n))) := by
      have h2 := htr.choose_spec.2
      simpa only [one_mul] using h2
    have h := hcore.choose_spec.2 H hH a f htr.choose (V0.val.snd : E n → E n) hac haK hell hfc
      hfK ((has_weak_gradient_on_congr_ae hw.symm EventuallyEq.rfl).mp hwg)
      ((Lp.memLp _).ae_eq hw.symm) (Lp.memLp _) (zeroOnFlat_congr_ae j H hw hz) hweak
    refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1.trans hw,
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
      h.choose_spec.choose_spec.2.2.2.trans (mul_le_mul' le_rfl (add_le_add hwsup le_rfl))⟩

/-- Step 4 (L∞ part): `‖U − Eh‖_{L∞(W*)} ≤ ‖u‖_{L∞(T)} + c` when `U = u ∘ Ψ`, `Ψ(W*) ⊆ T` (null sets
pulled back through the differentiable left inverse `χ`) and `Eh = Ê` with `|Ê| ≤ c` on `W*`. -/
theorem step4_linf {n : ℕ} (W H : TopologicalSpace.Opens (E n)) (Ψ χ : E n → E n) {T : Set (E n)}
    (hTm : MeasurableSet T) (hmaps : Set.MapsTo Ψ (H : Set (E n)) T)
    (hχΨ : ∀ y ∈ (H : Set (E n)), χ (Ψ y) = y) (hχd : DifferentiableOn ℝ χ (Ψ '' (H : Set (E n))))
    (u : ↥(Sobolev.h1_subspace W))
    (hm : AEStronglyMeasurable (fun z => (u.val.fst : E n → ℝ) (Ψ z))
      (volume.restrict (H : Set (E n))))
    (U Eh : ↥(Sobolev.h1_subspace H))
    (hU1 : (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))]
      (fun z => (u.val.fst : E n → ℝ) (Ψ z)))
    (Ê : E n → ℝ) (hEh1 : (Eh.val.fst : E n → ℝ) =ᵐ[volume.restrict (H : Set (E n))] Ê)
    {c : ℝ} (hÊb : ∀ z ∈ (H : Set (E n)), |Ê z| ≤ c) :
    eLpNorm ((U - Eh : ↥(Sobolev.h1_subspace H)).val.fst : E n → ℝ) ∞
        (volume.restrict (H : Set (E n))) ≤
      eLpNorm (u.val.fst : E n → ℝ) ∞ (volume.restrict T) + ENNReal.ofReal c := by
  have hHm : MeasurableSet (H : Set (E n)) := H.isOpen.measurableSet
  have hsub : ((U - Eh : ↥(Sobolev.h1_subspace H)).val.fst : E n → ℝ) =ᵐ[
      volume.restrict (H : Set (E n))] (fun z => (u.val.fst : E n → ℝ) (Ψ z)) - Ê := by
    have e : (U - Eh : ↥(Sobolev.h1_subspace H)).val.fst = U.val.fst - Eh.val.fst := rfl
    rw [e]
    filter_upwards [Lp.coeFn_sub U.val.fst Eh.val.fst, hU1, hEh1] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  rw [eLpNorm_congr_ae hsub]
  refine (eLpNorm_sub_le le_top).trans (add_le_add
    (gt836_v10_eLpNorm_top_comp_le hHm hTm _ hmaps hχΨ hχd hm) ?_)
  rw [eLpNorm_exponent_top ((Lp.aestronglyMeasurable Eh.val.fst).congr hEh1)]
  exact eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem hHm fun z hz => by
    rw [Real.norm_eq_abs]; exact hÊb z hz)

end PaperFormalization.Internal.GT836V11

end
