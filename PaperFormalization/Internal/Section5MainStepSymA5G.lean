module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHPatchDecayAux
public import PaperFormalization.Internal.Section5UHPatchDecayGeom
public import PaperFormalization.Internal.Section5UHPatchDecayPush
public import PaperFormalization.Internal.Section5MainStepSymA5GSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Theorems 1.1 / 1.5, patch estimate with a general profile: `patch_l2_from_profile_statement`

The patch estimate (`section5_patch_l2_from_sphere_decay`) with a general radial profile `Φ ≥ 0`, monotone on
`(0, R/4)`, in place of `A (ε + ρ²)^{β/2}`. On the doubled patch `N₂` of a centre with `‖ξ‖ < R/16`:
`|V − v ∘ π| ≤ 40 L r^β` pointwise, and `‖v ∘ π − c₀‖_{L²(N₂)} ≤ (K_A/52) Φ(‖ξ‖+2r) |N₂|^{1/2}`
(`section5_stepsym_sphere_term_profile`); hence the claim with `C = max 40 K_A` (before β). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- the profile patch estimate. Patch `L²` amplitude from a monotone sphere-decay profile plus a vertical deviation bound. -/
theorem section5_patch_l2_from_profile : patch_l2_from_profile_statement := by
  intro n hd R c₁ c₂ hR hc₁ hc₂
  set KA : ℝ := 52 ^ 2 * 6 ^ (n - 1) * (8 + 36 * c₂) / min 1 c₁ + 1 with hKA
  have hKA0 : 0 ≤ KA := by
    have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
    rw [hKA]
    positivity
  refine ⟨max 40 KA, by positivity, ?_⟩
  intro β hβ ε L c₀ Φ a Q h V v hε hεR hL hg hΦ0 hΦm δ X hVc hvc hdev hsph x₀ hx₀ ξ r
  obtain ⟨-, hx₀R, hx₀1, hx₀2, hx₀ξ⟩ := hx₀
  have hξ : ‖ξ‖ < R / 16 := by simpa only [sub_zero] using hx₀ξ
  obtain ⟨hr0, hr2, -, -, hρm⟩ : 0 < r ∧ 16 * r ^ 2 = ε + ‖ξ‖ ^ 2 ∧ ‖ξ‖ ≤ 4 * r ∧
      ε ≤ 16 * r ^ 2 ∧ ‖ξ‖ + 2 * r < R / 4 := section5_pd_centre hR hε hεR hξ
  set N₂ := section3GapSet Set.univ a Q ε R h ξ (2 * r) with hN₂
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hN₂o : IsOpen N₂ := section5_uh_gap_set_isOpen a Q ε R h hhc ξ (2 * r)
  have hN₂m : MeasurableSet N₂ := hN₂o.measurableSet
  have hπ : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hmemN₂ : Set.MapsTo (fun x => (Q (x - a)).fst) N₂
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4)) := by
    intro x hx
    obtain ⟨-, -, -, -, h4⟩ := hx
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' (Q (x - a)).fst ξ
    linarith
  have hN₂sub : N₂ ⊆ section3GapSet Set.univ a Q ε R h 0 R := by
    rintro x ⟨-, h1, h2, h3, -⟩
    exact ⟨trivial, h1, h2, h3, by simpa only [sub_zero] using h1⟩
  have hx₀N₂ : x₀ ∈ N₂ := by
    refine ⟨trivial, hx₀R, hx₀1, hx₀2, ?_⟩
    simp only [ξ, sub_self, norm_zero]
    linarith
  have hvolpos : volume N₂ ≠ 0 := (hN₂o.measure_pos volume ⟨x₀, hx₀N₂⟩).ne'
  have hvoltop : volume N₂ ≠ (∞ : ℝ≥0∞) := section5_pd_patch_volume_ne_top a Q hg hc₂ hε ξ
  -- the vertical deviation, pointwise on the doubled patch
  have hdevN₂ : ∀ x ∈ N₂, ‖V x - v (Q (x - a)).fst‖ ≤ 40 * L * r ^ (β : ℝ) := by
    intro x hx
    have hxb := hmemN₂ hx
    obtain ⟨z, hz, hXz⟩ := section5_pd_X_inverse hc₁ hε a Q hg hx
    have hXz' : X (Q (x - a)).fst z = x := hXz
    have hb := hdev _ hxb z hz
    rw [hXz'] at hb
    have hx' := hx
    obtain ⟨-, -, -, -, hxξ⟩ := hx'
    have hw := section5_pd_weight_le hr2 hε.le hxξ
    have hrp := section5_pd_rpow_le hβ (by positivity) (by norm_num) hr0 hw
    rw [Real.norm_eq_abs]
    calc |V x - v (Q (x - a)).fst| ≤ L * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := hb
      _ ≤ L * (40 * r ^ (β : ℝ)) := mul_le_mul_of_nonneg_left hrp hL
      _ = 40 * L * r ^ (β : ℝ) := by ring
  -- measurability
  have hvπc : ContinuousOn (fun x => v (Q (x - a)).fst) N₂ := hvc.comp hπ.continuousOn hmemN₂
  have hVc' : ContinuousOn V N₂ := hVc.mono hN₂sub
  have hm1 : AEStronglyMeasurable (fun x => V x - v (Q (x - a)).fst) (volume.restrict N₂) :=
    (hVc'.sub hvπc).aestronglyMeasurable hN₂m
  have hm2 : AEStronglyMeasurable (fun x => v (Q (x - a)).fst - c₀) (volume.restrict N₂) :=
    (hvπc.sub continuousOn_const).aestronglyMeasurable hN₂m
  -- the two L² bounds
  have hEQ : eLpNorm (fun x => V x - v (Q (x - a)).fst) 2 (volume.restrict N₂) ≤
      volume N₂ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (40 * L * r ^ (β : ℝ)) := by
    have h1 := eLpNorm_le_of_ae_bound (p := 2) hm1 (ae_restrict_of_forall_mem hN₂m hdevN₂)
    simpa [Measure.restrict_apply_univ] using h1
  have hEP : eLpNorm (fun x => v (Q (x - a)).fst - c₀) 2 (volume.restrict N₂) ≤
      volume N₂ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (KA * Φ (‖ξ‖ + 2 * r) * (1 / 52)) :=
    section5_pd_eLpNorm_le_of_lintegral hm2
      (section5_stepsym_sphere_term_profile hd hc₁ hc₂ hε hΦ0 hΦm a Q hg hvc hsph hρm)
  -- assembly
  have hP : 0 ≤ r ^ (β : ℝ) := by positivity
  have hΦρ : 0 ≤ Φ (‖ξ‖ + 2 * r) := hΦ0 _
  have hsplit : (fun x => V x - c₀) =
      (fun x => V x - v (Q (x - a)).fst) + (fun x => v (Q (x - a)).fst - c₀) := by
    funext x
    simp only [Pi.add_apply]
    ring
  apply section5_pd_avg_le hvolpos hvoltop ((hVc'.sub continuousOn_const).aestronglyMeasurable hN₂m)
  calc eLpNorm (fun x => V x - c₀) 2 (volume.restrict N₂)
      ≤ eLpNorm (fun x => V x - v (Q (x - a)).fst) 2 (volume.restrict N₂) +
          eLpNorm (fun x => v (Q (x - a)).fst - c₀) 2 (volume.restrict N₂) := by
        rw [hsplit]
        exact eLpNorm_add_le (by norm_num)
    _ ≤ volume N₂ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (40 * L * r ^ (β : ℝ)) +
          volume N₂ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (KA * Φ (‖ξ‖ + 2 * r) * (1 / 52)) :=
        add_le_add hEQ hEP
    _ = volume N₂ ^ (2⁻¹ : ℝ) * (ENNReal.ofReal (40 * L * r ^ (β : ℝ)) +
          ENNReal.ofReal (KA * Φ (‖ξ‖ + 2 * r) * (1 / 52))) := by ring
    _ ≤ volume N₂ ^ (2⁻¹ : ℝ) *
          ENNReal.ofReal (max 40 KA * (Φ (‖ξ‖ + 2 * r) + L * r ^ (β : ℝ))) := by
        refine mul_le_mul_right ?_ _
        have hp1 : 0 ≤ 40 * L * r ^ (β : ℝ) := by positivity
        have hp2 : 0 ≤ KA * Φ (‖ξ‖ + 2 * r) * (1 / 52) := by positivity
        rw [← ENNReal.ofReal_add hp1 hp2]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 40 * (L * r ^ (β : ℝ)) ≤ max 40 KA * (L * r ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hL hP)
        have h2 : KA * Φ (‖ξ‖ + 2 * r) ≤ max 40 KA * Φ (‖ξ‖ + 2 * r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hΦρ
        have h3 : 0 ≤ KA * Φ (‖ξ‖ + 2 * r) := mul_nonneg hKA0 hΦρ
        calc 40 * L * r ^ (β : ℝ) + KA * Φ (‖ξ‖ + 2 * r) * (1 / 52) ≤
              40 * (L * r ^ (β : ℝ)) + KA * Φ (‖ξ‖ + 2 * r) := by nlinarith
          _ ≤ max 40 KA * (L * r ^ (β : ℝ)) + max 40 KA * Φ (‖ξ‖ + 2 * r) := add_le_add h1 h2
          _ = max 40 KA * (Φ (‖ξ‖ + 2 * r) + L * r ^ (β : ℝ)) := by ring

end PaperFormalization.Internal

end
