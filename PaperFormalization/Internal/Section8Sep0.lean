module

public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section8Sep0Point
public import PaperFormalization.Internal.Section8Linf
import PaperFormalization.Internal.Section2SepHolderAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The separated local Hölder estimate for the variable problem: `section8_separated_local_holder`

Variable-`γ` copy of `section2_separated_local_holder` (`Section2SepHolder`). Patches of radius
`t = min(r/2, r₀(B₀), r₀(B₁))`; the flux bound uses `γ₀` (`γᵢ ≥ γ₀` on `∂Dᵢ`), the `L∞` bound is
`section8_linf` (with `γᵢ` continuous on `∂Dᵢ` from the `Λ`-Lipschitz premise). The constant depends on
`(γ₀, B, β, r)` only (not on `Λ`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The separated local Hölder estimate of the plus phase. -/
theorem section8_separated_local_holder : s8_separated_local_holder_statement := by
  intro hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ Λ hγ₀ B hBb hBc hBβ r hr
  have hP := fun i : Fin 2 =>
    section8_sep0_patch hE1 hE2 n hn β hβ0 hβ1 (B i) (hBb i) (hBc i) (hBβ i)
  choose r₀ hr₀ hP using hP
  obtain ⟨t, ht, htr, htr₀⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r / 2 ∧ ∀ i, t ≤ r₀ i := by
    refine ⟨min (r / 2) (min (r₀ 0) (r₀ 1)), lt_min (by linarith) (lt_min (hr₀ 0) (hr₀ 1)),
      min_le_left _ _, Fin.forall_fin_two.2 ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩⟩
  have hPt := fun i : Fin 2 => hP i t ht (htr₀ i)
  choose CM hCM hPt using hPt
  obtain ⟨CV, hCV, hV⟩ := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (t / 4) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (CM 0 + CM 1) * (1 + 2 / γ₀) +
      CV * (1 + (2 * (t / 4)) ^ (1 - (β : ℝ))) := ⟨_, rfl⟩
  have hCM0 := (hCM 0).le
  have hCM1 := (hCM 1).le
  have hpow : 0 ≤ (2 * (t / 4)) ^ (1 - (β : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hK1 : (CM 0 + CM 1) * (1 + 2 / γ₀) ≤ K := by
    rw [hK]; exact le_add_of_nonneg_right (mul_nonneg hCV.le (by linarith))
  have hγ₀' : 0 ≤ 1 + 2 / γ₀ := add_nonneg zero_le_one (div_nonneg zero_le_two hγ₀.le)
  have hK2 : CV * (1 + (2 * (t / 4)) ^ (1 - (β : ℝ))) ≤ K := by
    rw [hK]; exact le_add_of_nonneg_left (mul_nonneg (by linarith) hγ₀')
  have hK0 : 0 ≤ K := le_trans (mul_nonneg hCV.le (by linarith)) hK2
  have hs : 0 < t / 4 := by linarith
  have hsβ : 0 < (t / 4) ^ (β : ℝ) := Real.rpow_pos_of_pos hs _
  have hCpos : 0 < K + (K + 2 * K / (t / 4) ^ (β : ℝ)) + 1 := by
    have : 0 ≤ 2 * K / (t / 4) ^ (β : ℝ) := div_nonneg (by linarith) hsβ.le
    linarith
  have hCMall : ∀ j : Fin 2, CM j ≤ CM 0 + CM 1 := Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  refine ⟨K + (K + 2 * K / (t / 4) ^ (β : ℝ)) + 1, hCpos, ?_⟩
  intro c D hpl Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap γ hγ hγbd hγlip k hk φ u hsol U i x₀ hx₀ hball
    hdisj
  have hγb : ∀ j, ∀ x ∈ frontier (D j : Set (𝔼 n)), γ₀ ≤ γ j x := fun j x hx => (hγbd j x hx).1
  have hγc : ∀ j, ContinuousOn (γ j) (frontier (D j : Set (𝔼 n))) := fun j =>
    section8_sep0_continuousOn _ (γ j) Λ (hγlip j)
  have hlinf := section8_linf n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  obtain ⟨w, hwC, hwae⟩ := section8_sep0_c1_rep hGT β hβ0 hβ1 hsol
  refine ⟨w, hwC.mono Set.inter_subset_left,
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwae, ?_⟩
  by_cases hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal = Φ := ⟨_, rfl⟩
  have hΦ : 0 ≤ Φ := hΦdef ▸ ENNReal.toReal_nonneg
  have hΦe : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := by
    rw [← hΦdef, ENNReal.ofReal_toReal hfin]
  have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hpt : ∀ x ∈ U ∩ Metric.ball x₀ r, |w x| ≤ K * Φ ∧ ∀ y ∈ U ∩ Metric.ball x₀ r,
      dist x y < t / 4 → |w x - w y| ≤ K * Φ * dist x y ^ (β : ℝ) := by
    intro x hx
    have hxr : dist x x₀ < r := hx.2
    by_cases hnear : ∃ p ∈ (D i : Set (𝔼 n)), dist x p < t / 2
    · obtain ⟨p, hp, hxp⟩ := hnear
      have hxD : x ∉ (D i : Set (𝔼 n)) := fun h => hx.1.2 (subset_closure (hDsub i h))
      obtain ⟨z, hz, hxz⟩ := section2_sep_holder_frontier_near _ (D i).isOpen hxD hp hxp
      have hzball : Metric.ball z (4 * t) ⊆ Metric.ball x₀ (4 * r) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        have h1 := dist_triangle y z x
        have h2 := dist_triangle y x x₀
        rw [dist_comm z x] at h1
        linarith
      have hN := section8_sep0_near hsol section8_linf hΩc hDc γ₀ hγ₀ hγb hγc β (B i) i (c i) (hpl i) t (CM i) (hCM i)
        (hPt i) hfin w hwC hwae z hz (hzball.trans hball) (fun l hl => (hdisj l hl).mono_left hzball)
      rw [hΦdef] at hN
      obtain ⟨hvs, hvh⟩ := hN
      have hMK : CM i * (Φ + 2 / γ₀ * Φ) ≤ K * Φ := by
        have h1 : CM i * (Φ + 2 / γ₀ * Φ) = CM i * (1 + 2 / γ₀) * Φ := by ring
        have h2 : CM i * (1 + 2 / γ₀) ≤ (CM 0 + CM 1) * (1 + 2 / γ₀) :=
          mul_le_mul (hCMall i) (by linarith)
            hγ₀' (by linarith)
        rw [h1]
        exact mul_le_mul_of_nonneg_right (h2.trans hK1) hΦ
      have hxP : x ∈ U ∩ Metric.ball z t := ⟨hx.1, by rw [Metric.mem_ball]; linarith⟩
      refine ⟨(hvs x hxP).trans hMK, fun y hy hxy => ?_⟩
      have hyP : y ∈ U ∩ Metric.ball z t := by
        refine ⟨hy.1, ?_⟩
        rw [Metric.mem_ball]
        have := dist_triangle y x z
        rw [dist_comm y x] at this
        linarith
      exact (hvh x hxP y hyP).trans
        (mul_le_mul_of_nonneg_right hMK (Real.rpow_nonneg dist_nonneg _))
    · simp only [not_exists, not_and, not_lt] at hnear
      have hxb : Metric.ball x (t / 2) ⊆ Metric.ball x₀ (4 * r) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        have := dist_triangle y x x₀
        linarith
      have hdi : Disjoint (Metric.ball x (t / 2)) (closure (D i : Set (𝔼 n))) := by
        refine Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyD => ?_) Metric.isOpen_ball
        have := hnear y hyD
        rw [Metric.mem_ball, dist_comm] at hy
        linarith
      have hxU : Metric.ball x (2 * (t / 4)) ⊆ U := by
        rw [show 2 * (t / 4) = t / 2 by ring]
        exact section2_sep_holder_ball_subset _ _ (fun l => (D l : Set (𝔼 n))) i (hxb.trans hball)
          (fun l hl => (hdisj l hl).mono_left hxb) hdi
      have hF := section8_sep0_far hsol hlinf.1 β hβ0 hβ1 (t / 4) CV hs hCV hV hfin w hwC
        hwae x hxU
      rw [hΦdef] at hF
      obtain ⟨hws, hwh⟩ := hF
      have hxx : x ∈ Metric.ball x (t / 4) := Metric.mem_ball_self hs
      have hCVK : CV * Φ ≤ K * Φ :=
        mul_le_mul_of_nonneg_right
          (le_trans (le_mul_of_one_le_right hCV.le (by linarith)) hK2) hΦ
      have hCVK' : CV * Φ * (2 * (t / 4)) ^ (1 - (β : ℝ)) ≤ K * Φ := by
        have h1 : CV * Φ * (2 * (t / 4)) ^ (1 - (β : ℝ)) =
            CV * (2 * (t / 4)) ^ (1 - (β : ℝ)) * Φ := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (le_trans (mul_le_mul_of_nonneg_left (by linarith) hCV.le) hK2) hΦ
      refine ⟨(hws x hxx).trans hCVK, fun y _ hxy => ?_⟩
      have hyy : y ∈ Metric.ball x (t / 4) := by rw [Metric.mem_ball, dist_comm]; exact hxy
      exact (hwh x hxx y hyy).trans
        (mul_le_mul_of_nonneg_right hCVK' (Real.rpow_nonneg dist_nonneg _))
  have hglue := section2_sep_holder_value_gluing β hβ0 (U ∩ Metric.ball x₀ r) w (K * Φ) (K * Φ)
    (t / 4) (mul_nonneg hK0 hΦ) (mul_nonneg hK0 hΦ) hs (fun x hx => (hpt x hx).1)
    (fun x hx y hy hxy => (hpt x hx).2 y hy hxy)
  refine hglue.trans ?_
  rw [hΦe, ← ENNReal.ofReal_mul hCpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K * Φ + (K * Φ + 2 * (K * Φ) / (t / 4) ^ (β : ℝ)) =
      (K + (K + 2 * K / (t / 4) ^ (β : ℝ))) * Φ := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith) hΦ

end PaperFormalization.Internal

end
