module

public import PaperFormalization.Frozen.GTInteriorC1Alpha
public import PaperFormalization.Frozen.GTC1AlphaNorm
public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Internal.GT836InteriorHelpers
public import PaperFormalization.Internal.GT836FixedGeometry
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Outer Dirichlet estimate, helper: the GT 8.36 input on the fixed upper half ball with the flat Dirichlet portion

`gt_core`: GT 8.36 (`GT836V12.gt836_variable_statement`) specialised to `W* = B(0,2) ∩ {x_j > 0}`,
`T* = B(0,2) ∩ {x_j = 0}`, `S* = B(0,1) ∩ {x_j ≥ 0}`, `d' = 1`, `g = 0`, general `C^β` coefficients
and divergence datum; the boundary charts of `T*` are identities (`coord_gt_interior_c1_alpha`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators RealInnerProductSpace

namespace PaperFormalization.Internal.GT836V11

open PaperFormalization

/-- The Hölder seminorm of a constant function, in lambda form. -/
theorem eHolderNorm_fun_const' {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (β : ℝ≥0) (y : Y) : eHolderNorm β (fun _ : X => y) = 0 :=
  eHolderNorm_const X β y

/-- The GT `C^α` quantity of a constant `κ` is at most `|κ|`. -/
theorem const_c0_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ≥0) (κ : ℝ) :
    (⨆ _x : S, ENNReal.ofReal |κ|) + eHolderNorm β (fun _ : S => κ) ≤ ENNReal.ofReal |κ| := by
  rw [eHolderNorm_fun_const', add_zero]
  exact iSup_le fun _ => le_rfl

/-- A continuous linear functional is `C^{1,α}` in the GT interior sense on every open set. -/
theorem clm_gt_interior_c1_alpha {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    PaperFormalization.Holder.gt_interior_c1_alpha W α ℓ := by
  refine ⟨hα0, hα1, ℓ.contDiff.contDiffOn, fun K hK _ => ⟨fun x _ => ℓ.differentiableAt, ?_⟩⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  simp only [PaperFormalization.Holder.gt_c1_alpha_norm, ContinuousLinearMap.fderiv]
  have hconst : ∀ i : Fin n, eHolderNorm α
      (fun _ : K => ℓ (PiLp.single 2 i (1 : ℝ))) = 0 := fun i =>
    eHolderNorm_const K α _
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := ‖ℓ‖ * R))
    apply ENNReal.ofReal_le_ofReal
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
      simpa using hR x.2
    calc |ℓ x| = ‖ℓ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖(x : EuclideanSpace ℝ (Fin n))‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · refine lt_of_le_of_lt (iSup_le fun i => iSup_le fun _ => ?_)
      (ENNReal.ofReal_lt_top (r := ∑ i : Fin n, |ℓ (PiLp.single 2 i (1 : ℝ))|))
    apply ENNReal.ofReal_le_ofReal
    exact Finset.single_le_sum (f := fun i : Fin n => |ℓ (PiLp.single 2 i (1 : ℝ))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  · exact lt_of_le_of_lt (iSup_le fun i => (hconst i).le) ENNReal.zero_lt_top

/-- Coordinate projections are `C^{1,α}` in the GT interior sense. -/
theorem coord_gt_interior_c1_alpha {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (i : Fin n) :
    PaperFormalization.Holder.gt_interior_c1_alpha W α
      (fun y : EuclideanSpace ℝ (Fin n) => y i) :=
  clm_gt_interior_c1_alpha W hα0 hα1 (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)

/-- Inside the ball of radius two, the frontier of the upper half ball is the flat portion. -/
theorem half_ball_frontier_coord {n : ℕ} (j : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 2)
    (hfr : y ∈ frontier {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j}) :
    y j = 0 := by
  have hcj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hopen : IsOpen {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
    change IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 ∩ {x | 0 < x j})
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)
  have hnot : y ∉ {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
    have h := hfr
    rw [hopen.frontier_eq] at h
    exact h.2
  have hle : y j ≤ 0 := by
    by_contra h
    exact hnot ⟨mem_ball_zero_iff.2 hy, lt_of_not_ge h⟩
  have hcl : y ∈ closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} :=
    frontier_subset_closure hfr
  have hge : 0 ≤ y j := by
    have hsub : closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} ⊆
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x j} :=
      closure_minimal (fun x hx => le_of_lt hx.2) (isClosed_le continuous_const hcj)
    exact hsub hcl
  exact le_antisymm hle hge


/-- GT 8.36 on the fixed upper half ball `W* = B(0,2) ∩ {x_j > 0}` with the flat portion
`T* = B(0,2) ∩ {x_j = 0}`, `S* = B(0,1) ∩ {x_j ≥ 0}`, `d' = 1`, `g = 0`, general `C^β` coefficients
`a` and divergence datum `f`, `C¹` interior tests. The boundary charts of `T*` are identities. -/
theorem gt_core
    (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (lam K' : ℝ) (hlam : 0 < lam) (hK' : 0 < K') :
    ∃ C : ℝ, 0 < C ∧
    ∀ (H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (H : Set (EuclideanSpace ℝ (Fin n))) =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} →
    ∀ (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    (∀ i k, ContinuousOn (a i k) (closure (H : Set (EuclideanSpace ℝ (Fin n))))) →
    (∀ i k, (⨆ x : H, ENNReal.ofReal |a i k x|) +
        eHolderNorm β (fun x : H => a i k x) ≤ ENNReal.ofReal K') →
    (∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, a i k x * ξ i * ξ k) →
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n)))
      (closure (H : Set (EuclideanSpace ℝ (Fin n)))) →
    (⨆ x : H, ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖) +
      eHolderNorm β (fun x : H =>
        (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))) < ⊤ →
    Sobolev.has_weak_gradient_on H u Du →
    MemLp u 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) →
    MemLp Du 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) →
    (let μ := MeasureTheory.volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))
     ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        PaperFormalization.Sobolev.has_weak_gradient_on H (fun x => max (ε * u x) 0) h ∧
        MeasureTheory.MemLp (fun x => max (ε * u x) 0) 2 μ ∧ MeasureTheory.MemLp h 2 μ ∧
        ∃ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
          (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          (∀ k : ℕ,
            ContinuousOn (v k) (closure (H : Set (EuclideanSpace ℝ (Fin n)))) ∧
            ContinuousOn (G k) (closure (H : Set (EuclideanSpace ℝ (Fin n)))) ∧
            (∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))), HasFDerivAt (v k) (innerSL ℝ (G k x)) x) ∧
            IsCompact (closure {x : EuclideanSpace ℝ (Fin n) |
              x ∈ closure (H : Set (EuclideanSpace ℝ (Fin n))) ∧ v k x ≠ 0}) ∧
            Disjoint (closure {x : EuclideanSpace ℝ (Fin n) |
              x ∈ closure (H : Set (EuclideanSpace ℝ (Fin n))) ∧ v k x ≠ 0})
              {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | x j = 0} ∧
            PaperFormalization.Sobolev.has_weak_gradient_on H (v k) (G k) ∧
            MeasureTheory.MemLp (v k) 2 μ ∧ MeasureTheory.MemLp (G k) 2 μ) ∧
          Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => v k x - max (ε * u x) 0) 2 μ)
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => G k x - h x) 2 μ)
            Filter.atTop (nhds 0)) →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) →
      (∫ x, (∑ i, ∑ k, a i k x * Du x k * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, (∑ i, f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      v =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))] u ∧
      ContDiffOn ℝ 1 v (H : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))), HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | 0 ≤ x j}, ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | 0 ≤ x j},
            ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β
            (fun x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | 0 ≤ x j} => Dv x i)) ≤
        ENNReal.ofReal C *
          ((⨆ x : H, ENNReal.ofReal |u x|) +
            ((⨆ x : H,
                ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖) +
              eHolderNorm β (fun x : H =>
                (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))))) := by
  obtain ⟨C, hC, hmain⟩ := hGT n hn β hβ0 hβ1 lam K' 1 hlam hK' one_pos
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | x j = 0}
  refine ⟨C, hC, ?_⟩
  intro H hH a f u Du hac hab hell hfc hfn hw hu hDu hzero htest
  obtain ⟨-, hconn, hcpt, hclS, hTfr, hdist⟩ := gt836_fixed_geometry n j
  have habs : ∀ i k, ∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin n))), |a i k x| ≤ K' := by
    intro i k x hx
    have h1 : ENNReal.ofReal |a i k x| ≤ ENNReal.ofReal K' :=
      (le_iSup (fun y : H => ENNReal.ofReal |a i k y|) ⟨x, hx⟩).trans ((le_self_add).trans (hab i k))
    exact (ENNReal.ofReal_le_ofReal_iff hK'.le).1 h1
  obtain ⟨v, Dv, hvae, hint, -, -, hder, -, hbound⟩ :=
    hmain H {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | 0 ≤ x j}
      (by rw [hH]; exact hconn)
      (by rw [hH]; exact Metric.isBounded_ball.subset (fun x hx => hx.1))
      hcpt (by rw [hH]; exact hclS)
      (by rw [hH, ENNReal.ofReal_one]; exact hdist)
      (by rw [hH]; exact hTfr)
      (by
        intro x hx
        have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx.1
        have hyb : ∀ y ∈ Metric.ball x (2 - ‖x‖), ‖y‖ < 2 := fun y hy => by
          have h1 := norm_le_insert' y x
          rw [Metric.mem_ball, dist_eq_norm] at hy
          linarith
        refine ⟨2 - ‖x‖, by linarith, ?_, ⟨Metric.ball x (2 - ‖x‖), Metric.isOpen_ball⟩,
          id, id, j, Set.bijOn_id _, fun _ _ => rfl, fun _ _ => rfl,
          fun i => ⟨coord_gt_interior_c1_alpha _ hβ0 hβ1.le i,
            coord_gt_interior_c1_alpha _ hβ0 hβ1.le i⟩, ?_, ?_⟩
        · intro y hy
          have hy2 := hyb y hy.1
          have hfr : y ∈ frontier {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
            rw [← hH]; exact hy.2
          exact ⟨mem_ball_zero_iff.2 hy2, half_ball_frontier_coord j hy2 hfr⟩
        · intro y hy
          have hyH : y ∈ {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
            rw [← hH]; exact hy.2
          exact hyH.2
        · intro y hy
          have hy2 := hyb y hy.1
          have hfr : y ∈ frontier {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
            rw [← hH]; exact hy.2
          exact half_ball_frontier_coord j hy2 hfr)
      a f (fun _ => 0)
      (fun i k => by
        dsimp only
        exact ⟨hac i k, lt_of_le_of_lt (hab i k) ENNReal.ofReal_lt_top⟩)
      (fun i => by
        dsimp only
        refine ⟨continuousOn_const, lt_of_le_of_lt (const_c0_le _ β _) ENNReal.ofReal_lt_top⟩)
      (fun _ => MemLp.zero) MemLp.zero MemLp.zero
      (by
        dsimp only
        exact ⟨hfc, hfn⟩)
      (fun x hx ξ => by
        dsimp only
        exact (hell x hx ξ).ge)
      ((n : ℝ) * K') (mul_pos (by exact_mod_cast (by omega : 0 < n)) hK')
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
          (iSup_le fun _ => (const_c0_le _ β _).trans (by simp)))
          (max_le (iSup_le fun _ => iSup_le fun _ => by simp) (iSup_le fun _ => by simp)))
      u Du hw hu hDu hzero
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
  simp [eHolderNorm_fun_const']
  all_goals try rfl

end PaperFormalization.Internal.GT836V11

end
