module

public import PaperFormalization.Internal.Section5UHVerticalClosure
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the maximum-principle step (the maximum principle for harmonic functions) for the continuous extension of `∂ₙV`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The maximum-principle step of the vertical derivative bound: bounded face values and lateral values give the bound on
the 3R/8 gap. -/
theorem section5_vd_max_core (hn : 2 ≤ n) {R c₁ c₂ ε γ₀ γ K A : ℝ}
    (hR : 0 < R) (hc₂ : 0 < c₂) (hε : 0 < ε) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hK : 0 ≤ K)
    (hA : 0 < A) {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (hWb : Bornology.IsBounded W)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hV : ContDiffOn ℝ 1 V W) (hVK : ∀ x ∈ W, |V x| ≤ K)
    (hgK : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |g i t| ≤ K)
    (hharm : InnerProductSpace.HarmonicOnNhd
      (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) W)
    (hgrad : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), ‖ξ‖ < R / 2 → ∀ x ∈ W,
      ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ → section3Scale ε ξ * ‖fderiv ℝ V x‖ ≤ A * K)
    (hlimD : ∀ x ∈ closure W, ‖(Q (x - a)).fst‖ < R / 2 →
      ∃ L, Tendsto (fderiv ℝ V) (𝓝[W] x) (𝓝 L))
    (hface : ∀ (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin (n - 1))), ‖ξ‖ < R / 2 →
      Tendsto (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) -
          fderiv ℝ V x (Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ)))) +
          (if i = 0 then (1 : ℝ) else -1) *
            (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) * (V x - g i ξ)))
        (𝓝[W] (a + Q.symm (WithLp.toLp 2 (ξ, (if i = 0 then ε / 2 else -ε / 2) + h i ξ))))
        (𝓝 0)) :
    ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (3 * R / 8),
      |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤
        (32 * A / (3 * R) + 4 * A * c₂ + 2 * γ₀⁻¹ * (1 + c₂ * R)) * K := by
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he_def
  set C := 32 * A / (3 * R) + 4 * A * c₂ + 2 * γ₀⁻¹ * (1 + c₂ * R) with hC_def
  set Ω' := section3GapSet Set.univ a Q ε R h 0 (3 * R / 8) with hΩ'
  set dn : EuclideanSpace ℝ (Fin n) → ℝ := fun x => fderiv ℝ V x e with hdn
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hWo : IsOpen W := hW ▸ section3_gap_set_isOpen a Q ε R h hhc
  have hΩo : IsOpen Ω' := section5_uh_gap_set_isOpen a Q ε R h hhc 0 (3 * R / 8)
  have hΩW : Ω' ⊆ W := by
    intro x hx
    rw [hW]
    exact ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_zero]; exact hx.2.1⟩
  have hne : ‖e‖ = 1 := by
    rw [he_def, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  have hdnc : ContinuousOn dn W :=
    (hV.continuousOn_fderiv_of_isOpen hWo le_rfl).clm_apply continuousOn_const
  set f := extendFrom W dn with hf_def
  have hf_eq : ∀ x ∈ W, f x = dn x := extendFrom_extends hdnc
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  -- limits of the vertical derivative on the closure of the 3R/8 gap
  have hclΩ : ∀ y ∈ closure Ω', ‖(Q (y - a)).fst‖ ≤ 3 * R / 8 := fun y hy => section5_vd_closure_gap_norm hy
  have hlim : ∀ y ∈ closure Ω', ∃ l, Tendsto dn (𝓝[W] y) (𝓝 l) := by
    intro y hy
    obtain ⟨L, hL⟩ := hlimD y (closure_mono hΩW hy) (by linarith [hclΩ y hy])
    exact ⟨L e, ((continuous_id.clm_apply continuous_const).tendsto L).comp hL⟩
  have hfc : ContinuousOn f (closure Ω') := continuousOn_extendFrom (closure_mono hΩW) hlim
  have hfh : InnerProductSpace.HarmonicOnNhd f Ω' := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] dn := by
      filter_upwards [hWo.mem_nhds (hΩW hx)] with y hy
      exact hf_eq y hy
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).2 (hharm x (hΩW hx))
  -- the frontier bound
  have hscale : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), 0 < section3Scale ε ξ ∧ ‖ξ‖ ≤ 4 * section3Scale ε ξ := by
    intro ξ
    rw [section3Scale]
    have h1 : 0 < ε + ‖ξ‖ ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    have : ‖ξ‖ ≤ Real.sqrt (ε + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hfront : ∀ y ∈ frontier Ω', |f y| ≤ C * K := by
    intro y hy
    rw [hΩo.frontier_eq] at hy
    obtain ⟨hyc, hyΩ⟩ := hy
    obtain ⟨ξ, hξ⟩ : ∃ ξ, (Q (y - a)).fst = ξ := ⟨_, rfl⟩
    have hξ38 : ‖ξ‖ ≤ 3 * R / 8 := by rw [← hξ]; exact hclΩ y hyc
    have hξR2 : ‖ξ‖ < R / 2 := by linarith
    obtain ⟨hr, hξr⟩ := hscale ξ
    by_cases hyW : y ∈ W
    · -- lateral point
      rw [hf_eq y hyW]
      have hξ' : 3 * R / 8 ≤ ‖ξ‖ := by
        by_contra hlt
        rw [not_le] at hlt
        have hyW' := hyW
        rw [hW] at hyW'
        exact hyΩ ⟨trivial, hyW'.2.1, hyW'.2.2.1, hyW'.2.2.2.1, by rw [sub_zero, hξ]; exact hlt⟩
      have hb := hgrad ξ hξR2 y hyW (by rw [hξ, sub_self, norm_zero]; exact hr)
      have hdn : |dn y| ≤ ‖fderiv ℝ V y‖ := by
        have := (fderiv ℝ V y).le_opNorm e
        rw [hne, mul_one, Real.norm_eq_abs] at this
        exact this
      have hr' : 3 * R / 32 ≤ section3Scale ε ξ := by linarith
      have hD : ‖fderiv ℝ V y‖ ≤ 32 * A * K / (3 * R) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hr' (norm_nonneg (fderiv ℝ V y))]
      have hC1 : 32 * A * K / (3 * R) ≤ C * K := by
        have e1 : 32 * A * K / (3 * R) = 32 * A / (3 * R) * K := by ring
        have h1 : 0 ≤ 4 * A * c₂ * K := by positivity
        have h2 : 0 ≤ 2 * γ₀⁻¹ * (1 + c₂ * R) * K := by positivity
        rw [e1, hC_def]
        linarith
      linarith
    · -- face point
      have hyW' : y ∈ closure (section3GapSet Set.univ a Q ε R h 0 R) := by
        rw [← hW]; exact closure_mono hΩW hyc
      have hyR : ‖ξ‖ < R := by linarith
      obtain ⟨i, hyi⟩ := section5_vd_closure_gap_eq_face hhc hyW' (by rw [hξ]; exact hyR)
        (by rw [← hW]; exact hyW)
      rw [hξ] at hyi
      obtain ⟨l, hl⟩ := hlim y hyc
      have hfy : f y = l := extendFrom_eq (closure_mono hΩW hyc) hl
      rw [hfy]
      have hres := hface i ξ hξR2
      rw [← hyi] at hres
      have hneb : (𝓝[W] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono hΩW hyc)
      -- eventually the point is in the patch around ξ
      have hpatch : ∀ᶠ x in 𝓝[W] y, x ∈ W ∧ ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ := by
        have h1 : ∀ᶠ x in 𝓝[W] y, x ∈ W := self_mem_nhdsWithin
        have h2 : ∀ᶠ x in 𝓝 y, ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ :=
          (isOpen_lt (hT.sub continuous_const).norm continuous_const).mem_nhds
            (by show ‖(Q (y - a)).fst - ξ‖ < _; rw [hξ, sub_self, norm_zero]; exact hr)
        exact h1.and (nhdsWithin_le_nhds h2)
      set τ := Q.symm (WithLp.toLp 2 (gradient (h i) ξ, (0 : ℝ))) with hτ
      set s := Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) with hs
      have hDh : ‖fderiv ℝ (h i) ξ‖ ≤ c₂ * ‖ξ‖ :=
        section3_graph_deriv_at_le hg hc₂ i (mem_ball_zero_iff.mpr hyR)
      have hτn : ‖τ‖ ≤ c₂ * ‖ξ‖ := by
        rw [hτ, LinearIsometryEquiv.norm_map]
        refine (section5_uh_toLp_norm_le _ _).trans ?_
        rw [abs_zero, add_zero]
        have : ‖gradient (h i) ξ‖ = ‖fderiv ℝ (h i) ξ‖ := by
          rw [gradient, LinearIsometryEquiv.norm_map]
        rw [this]; exact hDh
      have hs1 : s ≤ 1 + c₂ * R := by
        rw [hs, Real.sqrt_le_left (by positivity)]
        have : ‖fderiv ℝ (h i) ξ‖ ≤ c₂ * R := hDh.trans (mul_le_mul_of_nonneg_left hyR.le hc₂.le)
        linarith [mul_self_le_mul_self (norm_nonneg (fderiv ℝ (h i) ξ)) this, mul_pos hc₂ hR]
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hγinv : γ⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hγ
      have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
      have hgξ := hgK i ξ (mem_ball_zero_iff.mpr hyR)
      have hev : ∀ᶠ x in 𝓝[W] y, |dn x| -
          |fderiv ℝ V x e - fderiv ℝ V x τ + (if i = 0 then (1 : ℝ) else -1) *
            (γ⁻¹ * s * (V x - g i ξ))| ≤ C * K := by
        filter_upwards [hpatch] with x ⟨hxW, hxr⟩
        have hgr := hgrad ξ hξR2 x hxW hxr
        have hD : ‖fderiv ℝ V x‖ * ‖ξ‖ ≤ 4 * A * K := by
          have : ‖fderiv ℝ V x‖ * ‖ξ‖ ≤ ‖fderiv ℝ V x‖ * (4 * section3Scale ε ξ) :=
            mul_le_mul_of_nonneg_left hξr (norm_nonneg _)
          linarith
        have h1 : |fderiv ℝ V x τ| ≤ 4 * A * c₂ * K := by
          have := (fderiv ℝ V x).le_opNorm τ
          rw [Real.norm_eq_abs] at this
          refine this.trans ?_
          calc ‖fderiv ℝ V x‖ * ‖τ‖ ≤ ‖fderiv ℝ V x‖ * (c₂ * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hτn (norm_nonneg _)
            _ = c₂ * (‖fderiv ℝ V x‖ * ‖ξ‖) := by ring
            _ ≤ c₂ * (4 * A * K) := mul_le_mul_of_nonneg_left hD hc₂.le
            _ = 4 * A * c₂ * K := by ring
        have h2 : |(if i = 0 then (1 : ℝ) else -1) * (γ⁻¹ * s * (V x - g i ξ))| ≤
            2 * γ₀⁻¹ * (1 + c₂ * R) * K := by
          have hσ : |(if i = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
          rw [abs_mul, hσ, one_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hγpos),
            abs_of_nonneg hs0]
          have hV' : |V x - g i ξ| ≤ 2 * K := by
            have := section5_vd_abs_sub_le (V x) (g i ξ)
            linarith [hVK x hxW]
          calc γ⁻¹ * s * |V x - g i ξ| ≤ γ₀⁻¹ * (1 + c₂ * R) * (2 * K) := by
                gcongr
            _ = 2 * γ₀⁻¹ * (1 + c₂ * R) * K := by ring
        have h3 : |dn x| ≤ |fderiv ℝ V x e - fderiv ℝ V x τ + (if i = 0 then (1 : ℝ) else -1) *
            (γ⁻¹ * s * (V x - g i ξ))| + |fderiv ℝ V x τ| +
            |(if i = 0 then (1 : ℝ) else -1) * (γ⁻¹ * s * (V x - g i ξ))| := by
          have : dn x = (fderiv ℝ V x e - fderiv ℝ V x τ + (if i = 0 then (1 : ℝ) else -1) *
            (γ⁻¹ * s * (V x - g i ξ))) + fderiv ℝ V x τ -
            (if i = 0 then (1 : ℝ) else -1) * (γ⁻¹ * s * (V x - g i ξ)) := by
            rw [hdn]; ring
          rw [this]
          refine (section5_vd_abs_sub_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
        have hC2 : 4 * A * c₂ * K + 2 * γ₀⁻¹ * (1 + c₂ * R) * K ≤ C * K := by
          rw [hC_def]
          have : 0 ≤ 32 * A / (3 * R) * K := by positivity
          linarith
        linarith
      have ht : Tendsto (fun x => |dn x| -
          |fderiv ℝ V x e - fderiv ℝ V x τ + (if i = 0 then (1 : ℝ) else -1) *
            (γ⁻¹ * s * (V x - g i ξ))|) (𝓝[W] y) (𝓝 (|l| - |0|)) :=
        hl.abs.sub hres.abs
      rw [abs_zero, sub_zero] at ht
      exact le_of_tendsto ht hev
  -- maximum principle for `f` and `-f`
  have hn1 : 1 ≤ n := by omega
  have hΩb : Bornology.IsBounded Ω' := hWb.subset hΩW
  have hup := section5_harmonic_max_principle n hn1 Ω' f (C * K) hΩo hΩb hfc hfh
    (fun y hy => (le_abs_self _).trans (hfront y hy))
  have hlo := section5_harmonic_max_principle n hn1 Ω' (-f) (C * K) hΩo hΩb hfc.neg hfh.neg
    (fun y hy => (neg_le_abs _).trans (hfront y hy))
  intro x hx
  have h1 := hup x hx
  have h2 := hlo x hx
  rw [hf_eq x (hΩW hx)] at h1
  simp only [Pi.neg_apply] at h2
  rw [hf_eq x (hΩW hx)] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end PaperFormalization.Internal
