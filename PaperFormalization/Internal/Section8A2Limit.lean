module

public import PaperFormalization.Internal.Section8A2Robin
public import PaperFormalization.Internal.Section5UHVerticalLimit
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

/-! # Section 8, the vertical bound: the variable face residual tends to `0` (pointwise Robin condition in limit form)

Copy of `section5_vd_face_limit` for `A52.s8LocalSol`: at the face point over `ξ`, the residual
`∂ₑV − ∂_τV + ςᵢ Γᵢ(ξ)⁻¹ √(1 + |∇hᵢ(ξ)|²) (V − gᵢ(ξ))` tends to `0`; the γ-free Lipschitz lemma
`section5_vd_V_lipschitz` is reused. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- The variable pointwise Robin condition in limit form. -/
theorem section8_a2v_face_limit (hn : 2 ≤ n) {ε R c₁ c₂ A K : ℝ} {θ : ℝ≥0} (hθr : (0 : ℝ) < θ)
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA : 0 < A) (hK : 0 ≤ K)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R)) {Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hΓc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball 0 R))
    {u : ↥(Sobolev.h1_subspace W)}
    (hsol : s8LocalSol n hn W hb hl a Q ε R Γ h g u)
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
          ((Γ i ξ)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (V x - g i ξ)))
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
  have hzero := section8_a2v_face_zero hn hθr hε hR hc₁ hc₂ hg hW hgc hΓc hsol hV hsnd hVbc hVbu i hξ D₀ hH
    hr hhol
  rw [← hP, hVbP, map_sub] at hzero
  have ht : Tendsto (fun x => fderiv ℝ V x e -
        fderiv ℝ V x (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
        (if i = 0 then (1 : ℝ) else -1) *
          ((Γ i ξ)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (V x - g i ξ)))
      (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] P)
      (𝓝 (D₀ e - D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
        (if i = 0 then (1 : ℝ) else -1) *
          ((Γ i ξ)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (l - g i ξ)))) := by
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

end
