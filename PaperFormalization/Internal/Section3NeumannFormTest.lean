module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section4FlatteningCore
public import PaperFormalization.Internal.Section4FlatteningTransport
public import PaperFormalization.Internal.Section3LocalChartMaps
public import PaperFormalization.Internal.Section3LocalChartInverse
public import PaperFormalization.Internal.Section3LocalChartBijection
public import PaperFormalization.Internal.Section3LocalChartBlock
public import PaperFormalization.Internal.GapDomainData
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form, test transfer: `ψ = ζ ∘ Ψ⁻¹` is an admissible C¹ test of the C¹-test Robin identity. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFCylinder

open PaperFormalization.Section3

/-- The vertical-flattening inverse is C¹ on the whole open cylinder `‖(Q (x - a)).fst‖ < R`
(not only on the gap): its formula needs only `h₀, h₁ ∈ C¹(ball 0 R)` and `δ > 0` there. -/
theorem section3NF_flatteningInv_contDiffOn_cyl {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : section3_graph_geometry R c₁ c₂ (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (section4FlatteningInv ε h₀ h₁ a Q)
      {x | ‖(Q (x - a)).fst‖ < R} := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let tau : Section4FlatteningE n → Section4FlatteningE n := fun x => x - a
  let p : Section4FlatteningE n → Section4FlatteningE (n - 1) := fun x => pL (tau x)
  let q : Section4FlatteningE n → ℝ := fun x => qL (tau x)
  have htau : ContDiff ℝ 1 tau := by fun_prop
  have hp : ContDiff ℝ 1 p := pL.contDiff.comp htau
  have hq : ContDiff ℝ 1 q := qL.contDiff.comp htau
  have hpmap : Set.MapsTo p {x | ‖(Q (x - a)).fst‖ < R} (Metric.ball 0 R) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact hx
  have h₀p : ContDiffOn ℝ 1 (fun x => h₀ (p x)) {x | ‖(Q (x - a)).fst‖ < R} := ContDiffOn.comp h₀C1 hp.contDiffOn hpmap
  have h₁p : ContDiffOn ℝ 1 (fun x => h₁ (p x)) {x | ‖(Q (x - a)).fst‖ < R} := ContDiffOn.comp h₁C1 hp.contDiffOn hpmap
  have hδp : ContDiffOn ℝ 1 (fun x => section4FlatteningDelta ε h₀ h₁ (p x)) {x | ‖(Q (x - a)).fst‖ < R} := by
    change ContDiffOn ℝ 1 (fun x => ε + h₀ (p x) - h₁ (p x)) _
    exact ContDiffOn.sub (ContDiffOn.add contDiffOn_const h₀p) h₁p
  have hδne : ∀ x ∈ {x : Section4FlatteningE n | ‖(Q (x - a)).fst‖ < R}, section4FlatteningDelta ε h₀ h₁ (p x) ≠ 0 := fun x hx =>
    ne_of_gt (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom (hpmap hx)).2
  have hnum : ContDiffOn ℝ 1 (fun x => q x + ε / 2 - h₁ (p x)) {x | ‖(Q (x - a)).fst‖ < R} :=
    ContDiffOn.sub (ContDiffOn.add hq.contDiffOn contDiffOn_const) h₁p
  have hfrac : ContDiffOn ℝ 1
      (fun x => (q x + ε / 2 - h₁ (p x)) / section4FlatteningDelta ε h₀ h₁ (p x))
      {x | ‖(Q (x - a)).fst‖ < R} :=
    ContDiffOn.div hnum hδp hδne
  let coord : Section4FlatteningE n → Section4FlatteningE (n - 1) × ℝ := fun x =>
    (p x, 2 * ε * ((q x + ε / 2 - h₁ (p x)) / section4FlatteningDelta ε h₀ h₁ (p x)) - ε)
  have hcoord : ContDiffOn ℝ 1 coord {x | ‖(Q (x - a)).fst‖ < R} :=
    ContDiffOn.prodMk hp.contDiffOn
      (ContDiffOn.sub (ContDiffOn.mul contDiffOn_const hfrac) contDiffOn_const)
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  have hcoords : ContDiffOn ℝ 1 (fun x => lp (coord x)) {x | ‖(Q (x - a)).fst‖ < R} :=
    ContDiff.comp_contDiffOn lp.contDiff hcoord
  have houter : ContDiff ℝ 1
      (fun w : WithLp 2 (Section4FlatteningE (n - 1) × ℝ) => Q.symm w) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  change ContDiffOn ℝ 1 (fun x => Q.symm (lp (coord x))) {x | ‖(Q (x - a)).fst‖ < R}
  exact ContDiff.comp_contDiffOn houter hcoords

end NFCylinder

section NFTest

open PaperFormalization.Section3

variable {n : ℕ}

/-- Test transfer. For a C¹ test `ζ` with compact support in the open cylinder `‖z'‖ < 2`,
`ψ = ζ ∘ Ψ⁻¹` (extended by `0` off the cylinder `‖(Q (x - a)).fst‖ < R`) is a C¹ compactly
supported test vanishing on a collar of the lateral wall, with `ψ ∘ Ψ = ζ` on the slab. -/
theorem section3NF_test_transfer (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hlegal : ‖ξ‖ + 2 * r ≤ R)
    (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (ζ : Section4FlatteningE n → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2}) (ψ : Section4FlatteningE n → ℝ)
    (hψ : ∀ x, ψ x =
      if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0) :
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∃ η : ℝ, 0 < η ∧ ∀ x, R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0) ∧
      (∀ z ∈ section3LocalChartSlab Q r 2, ψ (section3LocalChartMap ε h a Q ξ r z) = ζ z) ∧
      (∀ x, 2 * r ≤ ‖(Q (x - a)).fst - ξ‖ → fderiv ℝ ψ x = 0) := by
  have hK : IsCompact (tsupport ζ) := hζc
  obtain ⟨ρ, hρ2, hρ⟩ : ∃ ρ : ℝ, ρ < 2 ∧ ∀ z, ζ z ≠ 0 → ‖(Q z).fst‖ < ρ := by
    rcases (tsupport ζ).eq_empty_or_nonempty with he | hne
    · refine ⟨1, by norm_num, fun z hz => ?_⟩
      have := subset_tsupport ζ (Function.mem_support.2 hz)
      rw [he] at this
      exact absurd this (Set.notMem_empty z)
    · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne
        (f := fun z => ‖(Q z).fst‖) (by fun_prop)
      have h2 : ‖(Q z₀).fst‖ < 2 := hζs hz₀
      refine ⟨(‖(Q z₀).fst‖ + 2) / 2, by linarith, fun z hz => ?_⟩
      have := isMaxOn_iff.1 hmax z (subset_tsupport ζ (Function.mem_support.2 hz))
      linarith
  have hkey : ∀ x, ζ (section3LocalChartInv ε h a Q ξ r x) ≠ 0 →
      ‖(Q (x - a)).fst - ξ‖ < ρ * r := by
    intro x hx
    have h1 := hρ _ hx
    rw [section3LocalChartInv_chart hε.ne' h a Q ξ r x] at h1
    simp only [WithLp.toLp_fst, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at h1
    rwa [inv_mul_lt_iff₀ hr, mul_comm] at h1
  have hCo : IsOpen {x : Section4FlatteningE n | ‖(Q (x - a)).fst‖ < R} :=
    isOpen_lt (by fun_prop) continuous_const
  have hΨinv : ContDiffOn ℝ 1 (section3LocalChartInv ε h a Q ξ r)
      {x | ‖(Q (x - a)).fst‖ < R} := by
    have hX := section3NF_flatteningInv_contDiffOn_cyl hε hc₁ (h 0) (h 1) (hg.1 0).2.2
      (hg.1 1).2.2 (section3LocalChart_geom_pair hg) a Q
    exact (section3LocalChartTinv_contDiff Q ξ r ε).comp_contDiffOn hX
  have hzero : ∀ x, ρ * r < ‖(Q (x - a)).fst - ξ‖ → ψ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    intro x hxm
    have hopen : IsOpen {y : Section4FlatteningE n | ρ * r < ‖(Q (y - a)).fst - ξ‖} :=
      isOpen_lt continuous_const (by fun_prop)
    exact Filter.eventually_of_mem (hopen.mem_nhds hxm) fun y hy => by
      rw [hψ]
      split_ifs with hyC
      · by_contra hne
        exact absurd (hkey y hne) (not_lt.2 (le_of_lt hy))
      · rfl
  refine ⟨?_, ?_, ⟨(2 - ρ) * r, by nlinarith, fun x hx => ?_⟩, fun z hz => ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖(Q (x - a)).fst‖ < R
    · have hev : ψ =ᶠ[nhds x] fun y => ζ (section3LocalChartInv ε h a Q ξ r y) :=
        Filter.eventually_of_mem (hCo.mem_nhds hx) fun y hy => by
          rw [hψ]; exact ite_eq_left hy
      exact (hζ.contDiffAt.comp x (hΨinv.contDiffAt (hCo.mem_nhds hx))).congr_of_eventuallyEq
        hev
    · have hxm : ρ * r < ‖(Q (x - a)).fst - ξ‖ := by
        have := norm_sub_norm_le (Q (x - a)).fst ξ
        have hx' := not_lt.1 hx
        nlinarith
      exact contDiffAt_const.congr_of_eventuallyEq (hzero x hxm)
  · obtain ⟨M₀, hM₀⟩ := hK.isBounded.exists_norm_le
    have hM₀0 : 0 ≤ max M₀ 0 := le_max_right _ _
    refine HasCompactSupport.intro (isCompact_closedBall a
      (R + (max M₀ 0 + r) / (2 * r) * (ε + 2 * c₂) + ε / 2 + c₂)) fun x hx => ?_
    by_contra hne
    apply hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hxC : ‖(Q (x - a)).fst‖ < R := by
      by_contra hC
      exact hne (by rw [hψ]; exact ite_eq_right hC)
    have hζx : ζ (section3LocalChartInv ε h a Q ξ r x) ≠ 0 := by
      intro h0; exact hne (by rw [hψ, ite_eq_left hxC]; exact h0)
    have hzb : ‖section3LocalChartInv ε h a Q ξ r x‖ ≤ max M₀ 0 :=
      (hM₀ _ (subset_tsupport ζ (Function.mem_support.2 hζx))).trans (le_max_left _ _)
    have hsnd := (section3LocalChart_chart_norm_le Q (section3LocalChartInv ε h a Q ξ r x)).2
    rw [section3LocalChartInv_chart hε.ne' h a Q ξ r x] at hsnd
    simp only [WithLp.toLp_snd] at hsnd
    have htb : (Q (x - a)).fst ∈ Metric.ball 0 R := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hb0 := (section3_graph_sup_bounds hg 0 htb).1
    have hb1 := (section3_graph_sup_bounds hg 1 htb).1
    rw [max_eq_left hc₂.le] at hb0 hb1
    have hδ := section4FlatteningDelta_lower_bound hε hc₁ (h 0) (h 1)
      (section3LocalChart_geom_pair hg) htb
    have hδle : section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst ≤ ε + 2 * c₂ := by
      rw [section4FlatteningDelta]
      linarith [abs_le.1 hb0, abs_le.1 hb1]
    have hu : |section3LocalChartU ε h a Q x| ≤ (max M₀ 0 + r) / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := hsnd.trans hzb
      have h3 := abs_sub_abs_le_abs_sub (2 * r * section3LocalChartU ε h a Q x) r
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r), abs_of_pos hr] at h3
      nlinarith
    have hsU : (Q (x - a)).snd = section3LocalChartU ε h a Q x *
        section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst - ε / 2 +
          h 1 (Q (x - a)).fst := by
      rw [section3LocalChartU, div_mul_cancel₀ _ hδ.2.ne']
      ring
    have hsb : |(Q (x - a)).snd| ≤
        (max M₀ 0 + r) / (2 * r) * (ε + 2 * c₂) + ε / 2 + c₂ := by
      rw [hsU]
      have e1 : |section3LocalChartU ε h a Q x *
          section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst| ≤
          (max M₀ 0 + r) / (2 * r) * (ε + 2 * c₂) := by
        rw [abs_mul, abs_of_pos hδ.2]
        exact mul_le_mul hu hδle hδ.2.le (by positivity)
      have e2 := abs_add_le (section3LocalChartU ε h a Q x *
        section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst - ε / 2) (h 1 (Q (x - a)).fst)
      have e3 := abs_sub (section3LocalChartU ε h a Q x *
        section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst) (ε / 2)
      rw [abs_of_pos (by positivity : (0 : ℝ) < ε / 2)] at e3
      linarith
    have hnorm : ‖x - a‖ ≤ ‖(Q (x - a)).fst‖ + |(Q (x - a)).snd| := by
      have := section3LocalChart_norm_toLp_le (Q (x - a)).fst (Q (x - a)).snd
      rw [Real.norm_eq_abs] at this
      rw [← Q.norm_map (x - a)]
      exact this
    linarith
  · rw [hψ]
    split_ifs with hxC
    · by_contra hz
      have h1 := hkey x hz
      have h2 := norm_le_norm_add_norm_sub' (Q (x - a)).fst ξ
      nlinarith
    · rfl
  · have hmem := section3LocalChartMap_mapsTo hn hε hr hc₁ hg a Q
      (ρ := 2) hball hz
    have hC : ‖(Q (section3LocalChartMap ε h a Q ξ r z - a)).fst‖ < R := hmem.2.1
    rw [hψ, ite_eq_left hC, section3LocalChart_left_inv hε hr hc₁ hg a Q hball hz]
  · have hxm : ρ * r < ‖(Q (x - a)).fst - ξ‖ := by nlinarith
    rw [(hzero x hxm).fderiv_eq]
    exact fderiv_const_apply 0

end NFTest

end PaperFormalization.Internal
