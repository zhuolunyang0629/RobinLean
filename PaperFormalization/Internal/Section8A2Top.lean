module

public import PaperFormalization.Internal.Section8A2Patch
public import PaperFormalization.Internal.Section8A2Limit
public import PaperFormalization.Internal.Section8A2Max
public import PaperFormalization.Internal.Section5UHVertical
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

/-! # Section 8, the vertical bound: `section8_vertical_bound_of_nodes: A52.s8_vertical_bound_of_nodes_statement`

Bounded vertical derivative in the thin gap for the variable local problem, from the variable
Theorem 3.1 (a hypothesis of the contract), GT 8.11 and Dong 2.7 (premises of the vertical bound). Variable analogue of
`section5_vertical_derivative_bound` with the constant-`γ` inputs replaced: patch bounds from the variable Theorem 3.1
(`section8_a2v_patch`), weak harmonicity / pointwise Robin condition from `A52.s8LocalSol` with face coefficient
`Γᵢ(t)⁻¹` (`section8_a2v_weak_harmonic`, `section8_a2v_face_limit`), and the maximum principle with the flux bound
`Γᵢ⁻¹ ≤ γ₀⁻¹` (`section8_a2v_max_core`). The constant `C = 32A/(3R) + 4Ac₂ + 2γ₀⁻¹(1 + c₂R)` depends only on
`(n, θ, γ₀, Λ, R, c₁, c₂)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- The vertical bound from the variable Theorem 3.1 (`A52.s8_vertical_bound_of_nodes_statement`). -/
theorem section8_vertical_bound_of_nodes : s8_vertical_bound_of_nodes_statement := by
  intro hT31 hD hGT811 n hn θ hθ hθ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨A, hA, hpatch⟩ := section8_a2v_patch hT31 hD n hn θ hθ hθ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨32 * A / (3 * R) + 4 * A * c₂ + 2 * γ₀⁻¹ * (1 + c₂ * R), by positivity, ?_⟩
  intro ε hε hεR hεR2 a Q h hg W hb hl hW Γ g u V K hK hΓ hsol hV hVu hVK hg0 hgK
  have hp := hpatch ε hε hεR hεR2 a Q h hg W hb hl hW Γ g u V K hK hΓ hsol hV hVu hVK hg0 hgK
  -- the face coefficients: `γ₀ ≤ Γᵢ` and `Γᵢ⁻¹` continuous on the chart ball
  have hΓlb : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, γ₀ ≤ Γ i t :=
    fun i t ht => ((hΓ i).1 t ht).1
  have hΓc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
    fun i => (hΓ i).2.1.continuousOn.inv₀ fun t ht => (hγ₀.trans_le (hΓlb i t ht)).ne'
  have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  -- the datum: bounded and continuous on the chart ball
  have hgK' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |g i t| ≤ K := by
    intro i t ht
    have hs : section3SupNorm (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K := le_trans le_self_add (hgK i)
    have := (section3SupNorm_le_iff (Metric.ball 0 R) (g i) K hK).1 hs t ht
    rwa [Real.norm_eq_abs] at this
  have hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R) := by
    intro i
    have hs : section3HolderSeminorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K :=
      le_trans le_add_self (hgK i)
    have hw := (section3HolderSeminorm_le_iff_holderWith θ (Metric.ball 0 R) (g i) K hK).1 hs
    exact continuousOn_iff_continuous_restrict.2 (hw.continuous hθ)
  -- interior smoothness and harmonicity
  have hlt : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, -ε / 2 + h 1 t < ε / 2 + h 0 t := by
    intro t ht
    have := section3_graph_gap_lower_bound (ε := ε) hc₁.le hg ht
    linarith
  have hWc : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]; exact section5_vd_gap_isConnected a Q ε R h hR hhc hlt
  have hweak := section8_a2v_weak_harmonic hn hW hsol
  obtain ⟨v₀, hv₀, hv₀u⟩ := section5_vd_gt811_laplace hGT811 hn W hb hWc u hweak
  have hVeq : Set.EqOn V v₀ (W : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.eqOn_open_of_ae_eq (hVu.trans hv₀u.symm) hWo hV.continuousOn hv₀.continuousOn
  have hVs : ContDiffOn ℝ ∞ V (W : Set (EuclideanSpace ℝ (Fin n))) := hv₀.congr hVeq
  have hsnd := section5_vd_snd_ae_eq_gradient u hV hVu
  have hΔ := section5_vd_laplacian_zero hWo hVs (fun ψ hψ hc hs =>
    (integral_congr_ae (hsnd.mono fun x hx => congrArg (fderiv ℝ ψ x) hx)).symm.trans
      (hweak ψ (hψ.of_le section5_vd_one_le_infty) hc hs))
  have hharm := section5_vd_dir_harmonic hWo hVs hΔ e
  -- gradient bounds and limits up to the faces
  have hgrad : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), ‖ξ‖ < R / 2 → ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ → section3Scale ε ξ * ‖fderiv ℝ V x‖ ≤ A * K :=
    fun ξ hξ => (hp ξ hξ).1
  have hscale : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), 0 < section3Scale ε ξ := by
    intro ξ
    rw [section3Scale]
    have : 0 < ε + ‖ξ‖ ^ 2 := by positivity
    positivity
  have hlegal : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), ‖ξ‖ < R / 2 → ‖ξ‖ + section3Scale ε ξ < R := by
    intro ξ hξ
    have := section5_legal_small_gap_scale _ R ε ξ hR hε hεR2 hξ.le
    have := hscale ξ
    linarith
  have hnbhd : ∀ x : EuclideanSpace ℝ (Fin n),
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q (y - a)).fst - (Q (x - a)).fst‖ < section3Scale ε (Q (x - a)).fst} ∈ 𝓝 x := by
    intro x
    exact (isOpen_lt (hT.sub continuous_const).norm continuous_const).mem_nhds
      (by show ‖(Q (x - a)).fst - (Q (x - a)).fst‖ < _; rw [sub_self, norm_zero]; exact hscale _)
  have hlimD : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst‖ < R / 2 →
      ∃ L, Tendsto (fderiv ℝ V) (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] x) (𝓝 L) := by
    intro x hx hxR
    refine section5_vd_exists_tendsto_of_holder hx (hnbhd x) (H := A * K / section3Scale ε (Q (x - a)).fst ^ (1 + (θ : ℝ)))
      (by have := hscale (Q (x - a)).fst; positivity) hθr ?_
    intro y hy z hz hyU hzU
    rw [dist_eq_norm]
    exact (hp _ hxR).2 y hy z hz hyU hzU
  have hlimV : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst‖ < R / 2 →
      ∃ l, Tendsto V (𝓝[(W : Set (EuclideanSpace ℝ (Fin n)))] x) (𝓝 l) := by
    intro x hx hxR
    have hr := hscale (Q (x - a)).fst
    have hL0 : 0 ≤ A * K / section3Scale ε (Q (x - a)).fst := by positivity
    refine section5_vd_exists_tendsto_of_holder hx (hnbhd x) (θ := 1)
      (H := A * K / section3Scale ε (Q (x - a)).fst *
        ((1 + 3 * c₂) + (ε + 2 * c₂) / ε * (1 + 3 * c₂))) (by positivity) one_pos ?_
    exact section5_vd_V_lipschitz hε hc₁ hc₂ hL0 hg hW hV (hlegal _ hxR) (fun y hy hyr => by
      have := hgrad _ hxR y hy hyr
      rw [le_div_iff₀ hr]
      linarith)
  -- the continuous extension of `V`
  set Vb := extendFrom (W : Set (EuclideanSpace ℝ (Fin n))) V with hVb
  have hVbc : ContinuousOn Vb (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}) :=
    continuousOn_extendFrom Set.inter_subset_left (fun x hx => hlimV x hx.1 hx.2)
  have hVbu : Vb =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) := by
    refine EventuallyEq.trans ?_ hVu
    filter_upwards [ae_restrict_mem hWo.measurableSet] with x hx
    exact extendFrom_extends hV.continuousOn x hx
  -- the pointwise Robin identity on the faces
  have hface := fun (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (hξ : ‖ξ‖ < R / 2) =>
    section8_a2v_face_limit hn hθr hε hR hc₁ hc₂ hA hK hg hW hgc hΓc hsol hV hsnd hVbc hVbu
      (fun x hx l hl => extendFrom_eq hx hl) hscale hnbhd (fun ξ hξ => (hp ξ hξ).2) hlimD hlimV i ξ hξ
  intro x hx
  exact section8_a2v_max_core hn hR hc₂ hε hγ₀ hΓlb hK hA hg hW hb hV hVK hgK' hharm hgrad hlimD hface x hx

end PaperFormalization.Internal

end
