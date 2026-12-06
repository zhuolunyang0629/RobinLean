module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.HolderNorm
import PaperFormalization.Internal.OrthonormalEpigraph
import PaperFormalization.Internal.LipschitzComponentsChart
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Collar shapes: connected exterior patches at a `C¹,β` boundary point

The vertical reflection of a `C¹,β` chart of `B` is a chart of the exterior of `closure B`; a small
connected patch of that exterior contains the exterior near the point, has the nearby frontier of `B` in
its closure, and gives a `C¹,β` chart at the point for every exterior set containing it. -/

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace PaperFormalization.Internal

/-- Reflection of the vertical coordinate of `WithLp 2 (X × ℝ)`. -/
noncomputable def section2CollarFlip (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ) :=
  (LinearIsometryEquiv.refl ℝ X).withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)

theorem section2_collar_flip_symm_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ)) (y : X) (t : ℝ) :
    (Q.trans (section2CollarFlip X)).symm (WithLp.toLp 2 (y, t)) =
      Q.symm (WithLp.toLp 2 (y, -t)) := rfl

/-- In a strict-epigraph chart, the closure is the closed epigraph. -/
theorem section2_collar_mem_closure_iff {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ)) {r : ℝ}
    {f : X → ℝ} (hf : ContinuousOn f (Metric.ball 0 r)) {B : Set E}
    (hB : ∀ (y : X) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t))
    {y : X} (hy : ‖y‖ < r) {t : ℝ} (ht : |t| < r) :
    x + Q.symm (WithLp.toLp 2 (y, t)) ∈ closure B ↔ f y ≤ t := by
  rw [closure_eq_self_union_frontier, mem_union, hB y t hy ht,
    mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hf hB hy ht]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩

/-- The flipped chart describes the exterior of the closure, inside a ball of radius `2`. -/
theorem section2_collar_exterior_chart {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ)) {r : ℝ}
    (hr1 : r ≤ 1) {f : X → ℝ} (hf : ContinuousOn f (Metric.ball 0 r)) {B : Set E}
    (hB : ∀ (y : X) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t))
    (y : X) (t : ℝ) (hy : ‖y‖ < r) (ht : |t| < r) :
    x + (Q.trans (section2CollarFlip X)).symm (WithLp.toLp 2 (y, t)) ∈
        (closure B)ᶜ ∩ Metric.ball x 2 ↔ -f y < t := by
  rw [section2_collar_flip_symm_apply]
  have hd : dist (x + Q.symm (WithLp.toLp 2 (y, -t))) x < 2 := by
    have := phase_cylinder_dist x Q y (-t)
    rw [abs_neg] at this
    linarith only [this, hy, ht, hr1]
  have hcl := section2_collar_mem_closure_iff x Q hf hB hy (t := -t) (by rwa [abs_neg])
  constructor
  · rintro ⟨h, -⟩
    have h' : ¬ f y ≤ -t := fun h' => h (hcl.mpr h')
    linarith only [h']
  · intro h
    refine ⟨fun h' => ?_, hd⟩
    have := hcl.mp h'
    linarith only [this, h]


/-- The `C¹,β` graph-chart condition at `x` for a set `K` (the body of
`section2_has_c1beta_boundary` at one frontier point). -/
def section2CollarChartAt {n : ℕ} (β : ℝ≥0) (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        f 0 = 0 ∧ ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
        MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f y) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
          (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ K ↔ f y < t)

/-- A connected exterior patch at `x`: it contains the exterior of `closure B` near `x`, has the
nearby frontier of `B` in its closure, and every exterior set containing it has a chart at `x`. -/
def section2CollarPatchAt {n : ℕ} (β : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ IsConnected W ∧
    W ⊆ (closure B)ᶜ ∩ Metric.ball x 2 ∧
    (∀ z, z ∉ closure B → z ∈ Metric.ball x ρ → z ∈ W) ∧
    frontier B ∩ Metric.ball x ρ ⊆ closure W ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin n)), W ⊆ K → Disjoint K (closure B) →
      section2CollarChartAt β K x

theorem section2_collar_holder_neg_restrict {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ≥0} {r s : ℝ} (hsr : s ≤ r) {f : X → ℝ}
    (hfH : MemHolder β (fun y : Metric.ball (0 : X) r => fderiv ℝ f y)) :
    MemHolder β (fun y : Metric.ball (0 : X) s => fderiv ℝ (fun z => -f z) y) := by
  obtain ⟨C, hC⟩ := hfH
  refine ⟨C, fun a b => ?_⟩
  simp only [fderiv_fun_neg, edist_neg_neg]
  exact hC ⟨a, Metric.ball_subset_ball hsr a.2⟩ ⟨b, Metric.ball_subset_ball hsr b.2⟩

/-- A connected exterior patch at a point of a `C¹,β` chart, with flipped charts for every
exterior set containing it. -/
theorem section2_collar_local_patch {n : ℕ} {β : ℝ≥0} {B : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf0 : f 0 = 0)
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 r))
    (hfH : MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f y))
    (hB : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t)) :
    section2CollarPatchAt β B x := by
  unfold section2CollarPatchAt section2CollarChartAt
  obtain ⟨L, T, hT, hL⟩ := (hf.contDiffAt (Metric.ball_mem_nhds 0 hr)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  set r₂ := min (min r 1) ε with hr₂_def
  have hr₂ : 0 < r₂ := lt_min (lt_min hr one_pos) hε
  have hr₂r : r₂ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂1 : r₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂ε : r₂ ≤ ε := min_le_right _ _
  have hfc : ContinuousOn f (Metric.ball 0 r₂) :=
    hf.continuousOn.mono (Metric.ball_subset_ball hr₂r)
  have hB₂ : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r₂ → |t| < r₂ →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t) :=
    fun y t hy ht => hB y t (hy.trans_le hr₂r) (ht.trans_le hr₂r)
  have hext := section2_collar_exterior_chart x Q hr₂1 hfc hB₂
  have hLip : LipschitzOnWith L (fun y => -f y) (Metric.ball 0 r₂) :=
    (hL.mono ((Metric.ball_subset_ball hr₂ε).trans hεT)).neg
  obtain ⟨W, δ, hWo, hWc, hWsub, hδ, hWball⟩ := exists_connected_lipschitz_chart x
    (Q.trans (section2CollarFlip _)) hr₂ (φ := fun y => -f y) (by simp [hf0]) hLip hext
  set ρ := min δ r₂ / 4 with hρ_def
  have hm : 0 < min δ r₂ := lt_min hδ hr₂
  have hρ : 0 < ρ := by positivity
  have h3ρδ : 3 * ρ ≤ δ := by
    have := min_le_left δ r₂
    rw [hρ_def]; linarith
  have h3ρr : 3 * ρ ≤ r₂ := by
    have := min_le_right δ r₂
    rw [hρ_def]; linarith
  refine ⟨ρ, hρ, W, hWo, hWc, hWsub, ?_, ?_, ?_⟩
  · intro z hz hzρ
    refine hWball z ⟨hz, ?_⟩ ?_
    · exact Metric.ball_subset_ball (by linarith) hzρ
    · exact Metric.ball_subset_ball (by linarith) hzρ
  · rintro z ⟨hzB, hzρ⟩
    set q := Q (z - x) with hq_def
    have hz_eq : x + Q.symm (WithLp.toLp 2 (q.fst, q.snd)) = z := by
      change x + Q.symm (Q (z - x)) = z
      rw [Q.symm_apply_apply, add_sub_cancel]
    have hqn : ‖q‖ < ρ := by
      rw [hq_def, Q.norm_map, ← dist_eq_norm]
      exact hzρ
    have hy : ‖q.fst‖ < ρ := (WithLp.norm_fst_le _ q).trans_lt hqn
    have ht : |q.snd| < ρ := by
      have := (WithLp.norm_snd_le _ q).trans_lt hqn
      rwa [Real.norm_eq_abs] at this
    have hfr : f q.fst = q.snd := by
      rw [← hz_eq] at hzB
      exact (mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hfc hB₂
        (by linarith) (by linarith)).mp hzB
    have hpath : ∀ τ : ℝ, z - τ • Q.symm (WithLp.toLp 2 (0, 1)) =
        x + (Q.trans (section2CollarFlip _)).symm (WithLp.toLp 2 (q.fst, τ - q.snd)) := by
      intro τ
      rw [section2_collar_flip_symm_apply]
      have hw : WithLp.toLp 2 (q.fst, -(τ - q.snd)) = q - τ • WithLp.toLp 2 (0, 1) := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp
      rw [hw, map_sub, map_smul, hq_def, Q.symm_apply_apply]
      abel
    apply mem_closure_of_tendsto (f := fun τ : ℝ => z - τ • Q.symm (WithLp.toLp 2 (0, 1)))
      (b := 𝓝[>] (0 : ℝ))
    · have hc : Tendsto (fun τ : ℝ => z - τ • Q.symm (WithLp.toLp 2 (0, 1))) (𝓝 0)
          (𝓝 (z - (0 : ℝ) • Q.symm (WithLp.toLp 2 (0, 1)))) :=
        (continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, sub_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hρ] with τ hτ
      rw [hpath τ]
      have hτ' : |τ - q.snd| < 2 * ρ := by
        rw [abs_lt] at ht ⊢
        constructor <;> linarith [hτ.1, hτ.2]
      have hΩ := (hext q.fst (τ - q.snd) (by linarith) (by linarith)).mpr (by linarith [hτ.1])
      refine hWball _ hΩ ?_
      have hd := phase_cylinder_dist x (Q.trans (section2CollarFlip _)) q.fst (τ - q.snd)
      rw [Metric.mem_ball]
      linarith
  · intro K hWK hKB
    refine ⟨ρ, hρ, Q.trans (section2CollarFlip _), fun y => -f y, by simp [hf0],
      hf.neg.mono (Metric.ball_subset_ball (by linarith)),
      section2_collar_holder_neg_restrict (by linarith) hfH, ?_⟩
    intro y t hy ht
    have hd := phase_cylinder_dist x (Q.trans (section2CollarFlip _)) y t
    have hcoord := hext y t (by linarith) (by linarith)
    constructor
    · intro h
      refine hcoord.mp ⟨fun h' => Set.disjoint_left.mp hKB h h', ?_⟩
      rw [Metric.mem_ball]
      linarith
    · intro h
      refine hWK (hWball _ (hcoord.mpr h) ?_)
      rw [Metric.mem_ball]
      linarith

end PaperFormalization.Internal

end
