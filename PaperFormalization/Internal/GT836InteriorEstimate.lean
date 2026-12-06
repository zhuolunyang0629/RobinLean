module

public import PaperFormalization.Internal.GT836InteriorStatements
import PaperFormalization.Internal.GT836InteriorHelpers
import PaperFormalization.Internal.GT836EmptyPortionBall
import PaperFormalization.Internal.GT836InteriorDistance
import PaperFormalization.Internal.Section2NormComparison
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.Normed.Module.Connected

/-! # GT 8.36: interior `C¹,β` estimate on concentric balls

`gt836_interior_core` applies the GT 8.36 input (hypothesis `gt836_variable_statement`)
with `a = I` (`λ = K = 1`, `Λ = n`), `f = g = 0`, `T = ∅`, `W = B(c, 2r)`, `S = B(c, r)`, `d' = r`
(GT distance between concentric balls), `zeroOnT` from the empty-boundary-portion lemma and `C¹` tests from the smooth-test identity. `gt836_interior_c1beta`
truncates the representative at `‖u‖_∞` first and compares the GT jet norm with
`section2C1BetaNorm` (`section2_gt_norm_comparison`, factor `√n`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- GT 8.36 specialised to `a = I`, `f = g = 0`, `T = ∅`, `W = B(c, 2r)`, `S = B(c, r)`. -/
theorem gt836_interior_core
    (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ1 : β < 1) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (c : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    Sobolev.has_weak_gradient_on ⟨Metric.ball c (2 * r), Metric.isOpen_ball⟩ u Du →
    MemLp u 2 (volume.restrict (Metric.ball c (2 * r))) →
    MemLp Du 2 (volume.restrict (Metric.ball c (2 * r))) →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball c (2 * r) →
      (∫ x, inner ℝ (Du x) (gradient ψ x) ∂volume.restrict (Metric.ball c (2 * r))) = 0) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      v =ᵐ[volume.restrict (Metric.ball c (2 * r))] u ∧
      ContDiffOn ℝ 1 v (Metric.ball c (2 * r)) ∧
      (∀ x ∈ Metric.ball c (2 * r), HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (⨆ x : Metric.ball c r, ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : Metric.ball c r, ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball c r => Dv x i)) ≤
        ENNReal.ofReal C * ⨆ x : Metric.ball c (2 * r), ENNReal.ofReal |u x| := by
  obtain ⟨C, hC, hmain⟩ := hGT n hn β hβ0 hβ1 1 1 r one_pos one_pos hr ∅
  refine ⟨C, hC, ?_⟩
  intro c u Du hw hu hDu htest
  have hsub : Metric.ball c r ⊆ Metric.ball c (2 * r) := Metric.ball_subset_ball (by linarith)
  have hvec : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    simp
  obtain ⟨v, Dv, hvae, hint, -, -, hder, -, hbound⟩ :=
    hmain ⟨Metric.ball c (2 * r), Metric.isOpen_ball⟩ (Metric.ball c r)
      (Metric.isConnected_ball (by positivity)) Metric.isBounded_ball
      Metric.isBounded_ball.isCompact_closure
      ((Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by linarith))).trans Set.subset_union_left)
      (gt836_ball_distance n (by omega) c r hr) (Set.empty_subset _)
      (fun x hx => absurd hx (Set.notMem_empty x))
      (fun i j _ => if i = j then 1 else 0) (fun _ _ => 0) (fun _ => 0)
      (fun i j => by
        dsimp only
        refine ⟨continuousOn_const, lt_of_le_of_lt (gt836_const_c0_le _ β _) ENNReal.ofReal_lt_top⟩)
      (fun i => by
        dsimp only
        refine ⟨continuousOn_const, lt_of_le_of_lt (gt836_const_c0_le _ β _) ENNReal.ofReal_lt_top⟩)
      (fun _ => MemLp.zero) MemLp.zero MemLp.zero
      (by
        dsimp only
        refine ⟨continuousOn_const, ?_⟩
        simp [hvec])
      (fun x _ ξ => by
        dsimp only
        rw [gt836_identity_quadratic_fin ξ, one_mul])
      (n : ℝ) (by exact_mod_cast (show 0 < n by omega))
      (fun x _ => ⟨gt836_identity_frobenius_fin (by omega), by simp⟩)
      (by
        dsimp only
        refine max_le (max_le (iSup_le fun i => iSup_le fun j => (gt836_const_c0_le _ β _).trans
            (ENNReal.ofReal_le_ofReal (gt836_identity_entry_abs_le i j)))
          (iSup_le fun _ => (gt836_const_c0_le _ β _).trans (by simp)))
          (max_le (iSup_le fun _ => iSup_le fun _ => by simp) (iSup_le fun _ => by simp)))
      u Du hw hu hDu
      (gt836_ball_empty_portion n c (2 * r) (by positivity) u Du hw hu hDu)
      (fun ψ hψ hc hs => by
        dsimp only
        have hL : ∀ x, (∑ i, (∑ j, (if i = j then (1 : ℝ) else 0) * Du x j + 0 * u x) *
            (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) - (∑ i, (0 : ℝ) * Du x i + 0 * u x) * ψ x) =
            inner ℝ (Du x) (gradient ψ x) := fun x => by
          rw [gt836_identity_flux_eq (Du x) _ ψ x rfl (u x)]
          simp
        simp only [hL]
        simp only [zero_mul, Finset.sum_const_zero, sub_zero, integral_zero]
        exact gt836_identity_c1_test (U := Metric.ball c (2 * r)) Metric.isOpen_ball
          measure_ball_lt_top.ne hDu htest ψ hψ hc hs)
  refine ⟨v, Dv, hvae, hint.2.2.1, hder, hbound.trans (le_of_eq ?_)⟩
  congr 1
  simp [hvec, gt836_eHolderNorm_fun_const]
  try rfl

/-- Interior `C¹,β` estimate on concentric balls for weakly harmonic `H¹` functions, conditional
on the GT 8.36 input (the hypothesis `gt836_variable_statement` of the statement). The GT input
is applied once, to an a.e. equal representative truncated at `‖u‖_∞` (or to `u` itself when
`‖u‖_∞ = ⊤`, where the bound is trivial). -/
theorem gt836_interior_c1beta : GT836V12.gt836_interior_c1beta_statement := by
  intro hGT n hn β hβ0 hβ1 r hr
  obtain ⟨C, hC, hcore⟩ := gt836_interior_core hGT n hn β hβ0 hβ1 r hr
  refine ⟨Real.sqrt n * C, by positivity, ?_⟩
  intro c u Du hw hu hDu htest
  have hK0 : ENNReal.ofReal (Real.sqrt n * C) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨w, hwae, hwsup⟩ : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      w =ᵐ[volume.restrict (Metric.ball c (2 * r))] u ∧
      ENNReal.ofReal (Real.sqrt n * C) *
          (⨆ x : Metric.ball c (2 * r), ENNReal.ofReal |w x|) ≤
        ENNReal.ofReal (Real.sqrt n * C) *
          eLpNorm u ∞ (volume.restrict (Metric.ball c (2 * r))) := by
    by_cases hM : eLpNorm u ∞ (volume.restrict (Metric.ball c (2 * r))) = ⊤
    · refine ⟨u, EventuallyEq.rfl, ?_⟩
      rw [hM, ENNReal.mul_top hK0]
      exact le_top
    · exact gt836_truncation_rep hu.aestronglyMeasurable hM _
  have hw' : Sobolev.has_weak_gradient_on ⟨Metric.ball c (2 * r), Metric.isOpen_ball⟩ w Du :=
    (has_weak_gradient_on_congr_ae hwae.symm EventuallyEq.rfl).mp hw
  have hwL : MemLp w 2 (volume.restrict (Metric.ball c (2 * r))) := (memLp_congr_ae hwae).mpr hu
  obtain ⟨v, Dv, hvae, hcd, hder, hbound⟩ := hcore c w Du hw' hwL hDu htest
  have hsub : Metric.ball c r ⊆ Metric.ball c (2 * r) := Metric.ball_subset_ball (by linarith)
  have hv : ∀ x ∈ Metric.ball c r, DifferentiableAt ℝ v x :=
    fun x hx => (hder x (hsub hx)).differentiableAt
  refine ⟨v, hv, hcd.mono hsub, ae_restrict_of_ae_restrict_of_subset hsub (hvae.trans hwae), ?_⟩
  have hpd (i : Fin n) (x : Metric.ball c r) :
      (fderiv ℝ v x) (PiLp.single 2 i (1 : ℝ)) = Dv x i := by
    rw [(hder x (hsub x.2)).fderiv, innerSL_apply_apply,
      show (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
        EuclideanSpace.basisFun (Fin n) ℝ i by simp [EuclideanSpace.basisFun_apply]]
    exact EuclideanSpace.inner_basisFun_real (Fin n) (Dv x) i
  have hgt : Holder.gt_c1_alpha_norm (Metric.ball c r) β ⟨v, hv⟩ =
      (⨆ x : Metric.ball c r, ENNReal.ofReal |v x|) +
        (⨆ i : Fin n, ⨆ x : Metric.ball c r, ENNReal.ofReal |Dv x i|) +
        (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball c r => Dv x i)) := by
    unfold Holder.gt_c1_alpha_norm
    simp only [hpd]
  calc Section2.section2C1BetaNorm β (Metric.ball c r) ⟨v, hv⟩
      ≤ ENNReal.ofReal (Real.sqrt n) * Holder.gt_c1_alpha_norm (Metric.ball c r) β ⟨v, hv⟩ :=
        (section2_gt_norm_comparison n (by omega) β (Metric.ball c r) ⟨v, hv⟩).2
    _ ≤ ENNReal.ofReal (Real.sqrt n) *
          (ENNReal.ofReal C * ⨆ x : Metric.ball c (2 * r), ENNReal.ofReal |w x|) := by
        rw [hgt]
        exact mul_le_mul_of_nonneg_left hbound zero_le
    _ = ENNReal.ofReal (Real.sqrt n * C) *
          ⨆ x : Metric.ball c (2 * r), ENNReal.ofReal |w x| := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    _ ≤ _ := hwsup

end PaperFormalization.Internal

end
