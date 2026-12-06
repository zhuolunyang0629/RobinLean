module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Internal.GT836InteriorHelpers
public import PaperFormalization.Internal.GT836EmptyPortionBall
public import PaperFormalization.Internal.GT836InteriorDistance
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Flat estimate helper: the GT 8.36 input on concentric balls with general coefficients, `T = ∅`, `g = 0` -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- GT 8.36 specialised to `T = ∅`, `W = B(0, 2ρ)`, `S = B(0, ρ)`, `g = 0`, general `C^β`
coefficients `a` and divergence datum `f`, with `C¹` tests. -/
theorem gt836_v10b_gt_core
    (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ1 : β < 1) (lam K' ρ : ℝ) (hlam : 0 < lam) (hK' : 0 < K') (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    (∀ i k, ContinuousOn (a i k) (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)))) →
    (∀ i k, (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ENNReal.ofReal |a i k x|) +
        eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) => a i k x) ≤
      ENNReal.ofReal K') →
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, a i k x * ξ i * ξ k) →
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n)))
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) →
    (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ),
        ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) =>
        (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))) < ⊤ →
    Sobolev.has_weak_gradient_on ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ u Du →
    MemLp u 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) →
    MemLp Du 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) →
      (∫ x, (∑ i, ∑ k, a i k x * Du x k * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) =
      ∫ x, (∑ i, f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))] u ∧
      ContDiffOn ℝ 1 v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ => Dv x i)) ≤
        ENNReal.ofReal C *
          ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ENNReal.ofReal |u x|) +
            ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ),
                ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖) +
              eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) =>
                (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))))) := by
  obtain ⟨C, hC, hmain⟩ := hGT n hn β hβ0 hβ1 lam K' ρ hlam hK' hρ ∅
  refine ⟨C, hC, ?_⟩
  intro a f u Du hac hab hell hfc hfn hw hu hDu htest
  have habs : ∀ i k, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), |a i k x| ≤ K' := by
    intro i k x hx
    have h1 : ENNReal.ofReal |a i k x| ≤ ENNReal.ofReal K' :=
      (le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) =>
        ENNReal.ofReal |a i k y|) ⟨x, hx⟩).trans ((le_self_add).trans (hab i k))
    exact (ENNReal.ofReal_le_ofReal_iff hK'.le).1 h1
  obtain ⟨v, Dv, hvae, hint, -, -, hder, -, hbound⟩ :=
    hmain ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ (Metric.ball 0 ρ)
      (Metric.isConnected_ball (by positivity)) Metric.isBounded_ball
      Metric.isBounded_ball.isCompact_closure
      ((Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by linarith))).trans Set.subset_union_left)
      (gt836_ball_distance n (by omega) 0 ρ hρ) (Set.empty_subset _)
      (fun x hx => absurd hx (Set.notMem_empty x))
      a f (fun _ => 0)
      (fun i k => by
        dsimp only
        exact ⟨hac i k, lt_of_le_of_lt (hab i k) ENNReal.ofReal_lt_top⟩)
      (fun i => by
        dsimp only
        refine ⟨continuousOn_const, lt_of_le_of_lt (gt836_const_c0_le _ β _) ENNReal.ofReal_lt_top⟩)
      (fun _ => MemLp.zero) MemLp.zero MemLp.zero
      (by
        dsimp only
        exact ⟨hfc, hfn⟩)
      (fun x hx ξ => by
        dsimp only
        exact (hell x hx ξ).ge)
      ((n : ℝ) * K') (by positivity)
      (fun x hx => by
        refine ⟨?_, by simp⟩
        have hsq : ∀ i k : Fin n, |a i k x| ^ 2 ≤ K' ^ 2 := fun i k =>
          pow_le_pow_left₀ (abs_nonneg _) (habs i k x hx) 2
        calc (∑ i : Fin n, ∑ k : Fin n, |a i k x| ^ 2) ≤ ∑ _i : Fin n, ∑ _k : Fin n, K' ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hsq i k
          _ = (n : ℝ) * ((n : ℝ) * K' ^ 2) := by simp
          _ ≤ ((n : ℝ) * K') ^ 2 := by ring_nf; exact le_rfl)
      (by
        dsimp only
        refine max_le (max_le (iSup_le fun i => iSup_le fun k => hab i k)
          (iSup_le fun _ => (gt836_const_c0_le _ β _).trans (by simp)))
          (max_le (iSup_le fun _ => iSup_le fun _ => by simp) (iSup_le fun _ => by simp)))
      u Du hw hu hDu
      (gt836_ball_empty_portion n 0 (2 * ρ) (by positivity) u Du hw hu hDu)
      (fun ψ hψ hc hs => by
        dsimp only
        have hL : ∀ x, (∑ i, (∑ j, a i j x * Du x j + 0 * u x) *
            (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) - (∑ i, (0 : ℝ) * Du x i + 0 * u x) * ψ x) =
            ∑ i, ∑ k, a i k x * Du x k * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) := fun x => by
          simp [Finset.sum_mul]
        have hR : ∀ x, (∑ i, f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) - (0 : ℝ) * ψ x =
            ∑ i, f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) := fun x => by simp
        simp only [hL, hR]
        exact htest ψ hψ hc hs)
  refine ⟨v, Dv, hvae, hint.2.2.1, hder, hbound.trans (le_of_eq ?_)⟩
  congr 2
  simp [gt836_eHolderNorm_fun_const]
  all_goals try rfl

end PaperFormalization.Internal

end
