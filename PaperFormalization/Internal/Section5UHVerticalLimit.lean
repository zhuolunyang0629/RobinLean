module

public import PaperFormalization.Internal.Section5UHVerticalRobin
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: `V` is Lipschitz near the faces, and the face residual tends to `0` (pointwise
Robin condition in limit form). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- `V` is Lipschitz on the part of the gap over a tangential ball where its gradient is bounded. -/
theorem section5_vd_V_lipschitz {ε R c₁ c₂ L r : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V W) {ξ : EuclideanSpace ℝ (Fin (n - 1))}
    (hξr : ‖ξ‖ + r < R)
    (hgrad : ∀ x ∈ W, ‖(Q (x - a)).fst - ξ‖ < r → ‖fderiv ℝ V x‖ ≤ L) :
    ∀ x ∈ W, ∀ y ∈ W, ‖(Q (x - a)).fst - ξ‖ < r → ‖(Q (y - a)).fst - ξ‖ < r →
      ‖V x - V y‖ ≤ (L * ((1 + 3 * c₂) + (ε + 2 * c₂) / ε * (1 + 3 * c₂))) * dist x y ^ (1 : ℝ) := by
  intro x hx y hy hxr hyr
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hWo : IsOpen W := hW ▸ section3_gap_set_isOpen a Q ε R h hhc
  set Λ := (ε + 2 * c₂) / ε with hΛ
  have hconv : Convex ℝ (Metric.ball ξ r) := convex_ball ξ r
  have hxb : (Q (x - a)).fst ∈ Metric.ball ξ r := by rw [Metric.mem_ball, dist_eq_norm]; exact hxr
  have hyb : (Q (y - a)).fst ∈ Metric.ball ξ r := by rw [Metric.mem_ball, dist_eq_norm]; exact hyr
  have hseg : segment ℝ (Q (y - a)).fst (Q (x - a)).fst ⊆ Metric.ball ξ r := hconv.segment_subset hyb hxb
  have hballR : Metric.ball ξ r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t ξ
    linarith
  have hx' := hx; have hy' := hy
  rw [hW] at hx' hy'
  have hbd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ε + h 0 t - h 1 t ≤ ε + 2 * c₂ := by
    intro t ht
    have h0 := (section3_graph_sup_bounds hg 0 ht).1
    have h1 := (section3_graph_sup_bounds hg 1 ht).1
    rw [max_eq_left hc₂.le] at h0 h1
    have := (abs_le.mp h0).1; have := (abs_le.mp h1).2; have := (abs_le.mp h0).2; have := (abs_le.mp h1).1
    linarith
  have hyR : (Q (y - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := hballR hyb
  have hlow : ε ≤ ε + h 0 (Q (y - a)).fst - h 1 (Q (y - a)).fst := by
    have := section3_graph_gap_lower_bound (ε := ε) hc₁.le hg hyR
    linarith
  have hinc := section5_uh_gap_path_increment (Λ := Λ) (v := V) (x := y) (y := x) hc₂ hε hL hg hc₁.le
    (hseg.trans hballR) hy'.2.2.1 hy'.2.2.2.1 hx'.2.2.1 hx'.2.2.2.1
    (fun t ht => by
      refine (hbd t (hballR (hseg ht))).trans ?_
      rw [hΛ, div_mul_eq_mul_div, le_div_iff₀ hε]
      have : 0 ≤ ε + 2 * c₂ := by positivity
      nlinarith)
    (fun z hz hz1 hz2 => by
      have hzW : z ∈ W := by
        rw [hW]
        exact ⟨trivial, mem_ball_zero_iff.mp (hballR (hseg hz)), hz1, hz2,
          by rw [sub_zero]; exact mem_ball_zero_iff.mp (hballR (hseg hz))⟩
      have hzr : ‖(Q (z - a)).fst - ξ‖ < r := by
        have := hseg hz; rw [Metric.mem_ball, dist_eq_norm] at this; exact this
      exact ⟨(hV.differentiableOn one_ne_zero z hzW).differentiableAt (hWo.mem_nhds hzW), hgrad z hzW hzr⟩)
  have e : Q (x - y) = Q (x - a) - Q (y - a) := by
    rw [← map_sub]; congr 1; abel
  have hdt : ‖(Q (x - a)).fst - (Q (y - a)).fst‖ ≤ dist x y := by
    have : (Q (x - a)).fst - (Q (y - a)).fst = (Q (x - y)).fst := by
      rw [e]; first | rfl | simp
    rw [this, dist_eq_norm, ← LinearIsometryEquiv.norm_map Q (x - y), WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖(Q (x - y)).snd‖])
  have hdz : |(Q (x - a)).snd - (Q (y - a)).snd| ≤ dist x y := by
    have : (Q (x - a)).snd - (Q (y - a)).snd = (Q (x - y)).snd := by
      rw [e]; first | rfl | simp
    rw [this, dist_eq_norm, ← LinearIsometryEquiv.norm_map Q (x - y), WithLp.prod_norm_eq_of_L2,
      ← Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖(Q (x - y)).fst‖])
  have ex : a + Q.symm (Q (x - a)) = x := by rw [Q.symm_apply_apply]; abel
  have ey : a + Q.symm (Q (y - a)) = y := by rw [Q.symm_apply_apply]; abel
  rw [Real.rpow_one, Real.norm_eq_abs]
  have hΛ0 : 0 ≤ Λ := by positivity
  calc |V x - V y| ≤ L * ((1 + 3 * c₂) * ‖(Q (x - a)).fst - (Q (y - a)).fst‖ +
        Λ * (|(Q (x - a)).snd - (Q (y - a)).snd| + 3 * c₂ * ‖(Q (x - a)).fst - (Q (y - a)).fst‖)) := hinc
    _ ≤ L * ((1 + 3 * c₂) * dist x y + Λ * (dist x y + 3 * c₂ * dist x y)) := by gcongr
    _ = L * ((1 + 3 * c₂) + Λ * (1 + 3 * c₂)) * dist x y := by ring

theorem section5_vd_face_limit (hn : 2 ≤ n) {ε R c₁ c₂ γ A K : ℝ} {θ : ℝ≥0} (hθr : (0 : ℝ) < θ)
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγpos : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    {u : ↥(Sobolev.h1_subspace W)}
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {Vb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hVbc : ContinuousOn Vb (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hVbu : Vb =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVbe : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ∀ l,
      Tendsto V (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] x) (𝓝 l) → Vb x = l)
    (hscale : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), 0 < section3Scale ε ξ)
    (hnbhd : ∀ x : EuclideanSpace ℝ (Fin n),
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q (y - a)).fst - (Q (x - a)).fst‖ < section3Scale ε (Q (x - a)).fst} ∈ 𝓝 x)
    (hp2 : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), ‖ξ‖ < R / 2 →
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
        ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ → ‖(Q (y - a)).fst - ξ‖ < section3Scale ε ξ →
        ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤
          A * K / section3Scale ε ξ ^ (1 + (θ : ℝ)) * ‖x - y‖ ^ (θ : ℝ))
    (hlimD : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst‖ < R / 2 →
      ∃ L, Tendsto (fderiv ℝ V) (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] x) (𝓝 L))
    (hlimV : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst‖ < R / 2 →
      ∃ l, Tendsto V (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] x) (𝓝 l))
    (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (hξ : ‖ξ‖ < R / 2) :
    Tendsto (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) -
        fderiv ℝ V x (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
        (if i = 0 then (1 : ℝ) else -1) *
          (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (V x - g i ξ)))
      (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))]
        (a + Q.symm (WithLp.toLp 2 (ξ, (if i = 0 then ε / 2 else -ε / 2) + h i ξ))))
      (𝓝 0) := by
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  set P := a + Q.symm (WithLp.toLp 2 (ξ, (if i = 0 then ε / 2 else -ε / 2) + h i ξ)) with hP
  have hξR : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
    mem_ball_zero_iff.mpr (by linarith)
  have hPcl : P ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))) := by
    have := section5_vd_face_mem_frontier hε hc₁ hg a Q i hξR
    rw [← hW] at this
    exact frontier_subset_closure this
  have hTP : (Q (P - a)).fst = ξ := by rw [hP, section5_vd_chart_point]; rfl
  obtain ⟨D₀, hD₀⟩ := hlimD P hPcl (by rw [hTP]; exact hξ)
  obtain ⟨l, hl⟩ := hlimV P hPcl (by rw [hTP]; exact hξ)
  have hVbP : Vb P = l := hVbe P hPcl l hl
  set r := section3Scale ε ξ with hr_def
  have hr := hscale ξ
  set H := A * K / r ^ (1 + (θ : ℝ)) with hH_def
  have hH : 0 ≤ H := by positivity
  have hhol : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - ξ‖ < r →
      ‖fderiv ℝ V x - D₀‖ ≤ H * ‖x - P‖ ^ (θ : ℝ) := by
    intro x hx hxr
    have hneb : (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hPcl
    have h1 : Tendsto (fun y => ‖fderiv ℝ V x - fderiv ℝ V y‖)
        (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P) (𝓝 ‖fderiv ℝ V x - D₀‖) :=
      (tendsto_const_nhds.sub hD₀).norm
    have h2 : Tendsto (fun y => H * ‖x - y‖ ^ (θ : ℝ))
        (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P) (𝓝 (H * ‖x - P‖ ^ (θ : ℝ))) := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => H * ‖x - y‖ ^ (θ : ℝ) :=
        continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
          fun _ => Or.inr hθr.le)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    have hU : {y : EuclideanSpace ℝ (Fin n) | ‖(Q (y - a)).fst - ξ‖ < r} ∈ 𝓝 P := by
      have := hnbhd P
      rwa [hTP] at this
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyr
    exact hp2 ξ hξ x hx y hy hxr hyr
  have hzero := section5_vd_face_zero hn hθr hε hR hc₁ hc₂ hγpos hg hW hgc hrob hV hsnd hVbc hVbu i hξ D₀ hH
    hr hhol
  rw [← hP, hVbP, map_sub] at hzero
  have ht : Tendsto (fun x => fderiv ℝ V x e -
        fderiv ℝ V x (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
        (if i = 0 then (1 : ℝ) else -1) *
          (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (V x - g i ξ)))
      (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P)
      (𝓝 (D₀ e - D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
        (if i = 0 then (1 : ℝ) else -1) *
          (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (l - g i ξ)))) := by
    have h1 : Tendsto (fun x => fderiv ℝ V x e) (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P) (𝓝 (D₀ e)) :=
      ((continuous_id.clm_apply continuous_const).tendsto D₀).comp hD₀
    have h2 : Tendsto (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))))
        (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P)
        (𝓝 (D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))))) :=
      ((continuous_id.clm_apply continuous_const).tendsto D₀).comp hD₀
    exact (h1.sub h2).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hl.sub tendsto_const_nhds)))
  convert ht using 2
  exact hzero.symm

end PaperFormalization.Internal
