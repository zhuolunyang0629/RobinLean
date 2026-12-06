module

public import PaperFormalization.Internal.Section3AffineDataAux
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-! # Section 3 normalized affine data: rescaled patch bounds

Sup and β-seminorm on `B(0, 2)` of the rescaled normalized data. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Sup and β-seminorm on `B(0, 2)` of the rescaling `z ↦ φ (ξ + r z)` of a function vanishing at
`ξ` with a mixed Hölder–Lipschitz increment bound on `B(ξ, 2r)`. -/
theorem section3_rescaled_patch_bounds {d : ℕ} (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (r a L : ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hL : 0 ≤ L) (hφξ : φ ξ = 0)
    (hφ : ∀ t ∈ Metric.ball ξ (2 * r), ∀ t' ∈ Metric.ball ξ (2 * r),
      |φ t - φ t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + L * ‖t - t'‖) :
    section3SupNorm (Metric.ball 0 2) (fun z => φ (ξ + r • z)) ≤
        ENNReal.ofReal (a * (2 * r) ^ (β : ℝ) + L * (2 * r)) ∧
      section3HolderSeminorm β (Metric.ball 0 2) (fun z => φ (ξ + r • z)) ≤
        ENNReal.ofReal (a * r ^ (β : ℝ) + 4 * L * r) := by
  have hmem : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      ξ + r • z ∈ Metric.ball ξ (2 * r) := by
    intro z hz
    have hz' : ‖z‖ < 2 := by simpa using hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith
  have hnorm : ∀ z w : EuclideanSpace ℝ (Fin d),
      ‖(ξ + r • z) - (ξ + r • w)‖ = r * ‖z - w‖ := by
    intro z w
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hβ' : (0 : ℝ) ≤ (β : ℝ) := β.2
  constructor
  · rw [section3SupNorm_le_iff _ _ (a * (2 * r) ^ (β : ℝ) + L * (2 * r)) (by positivity)]
    intro z hz
    have hξmem : ξ ∈ Metric.ball ξ (2 * r) := Metric.mem_ball_self (by positivity)
    have h1 := hφ _ (hmem z hz) ξ hξmem
    rw [hφξ, sub_zero] at h1
    have hzn : ‖(ξ + r • z) - ξ‖ ≤ 2 * r := by
      have := hmem z hz
      rw [Metric.mem_ball, dist_eq_norm] at this
      exact this.le
    show ‖φ (ξ + r • z)‖ ≤ _
    rw [Real.norm_eq_abs]
    calc |φ (ξ + r • z)| ≤ a * ‖(ξ + r • z) - ξ‖ ^ (β : ℝ) + L * ‖(ξ + r • z) - ξ‖ := h1
      _ ≤ a * (2 * r) ^ (β : ℝ) + L * (2 * r) := by
        gcongr
  · have hB : 0 ≤ a * r ^ (β : ℝ) + 4 * L * r := by positivity
    rw [section3HolderSeminorm_le_iff_all_pairs β _ _ _ hB]
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    rw [Subtype.edist_eq, edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ', ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    show |φ (ξ + r • z) - φ (ξ + r • w)| ≤ _
    rw [dist_eq_norm]
    have h1 := hφ _ (hmem z hz) _ (hmem w hw)
    rw [hnorm, Real.mul_rpow hr.le (norm_nonneg _)] at h1
    have hzw : ‖z - w‖ ≤ 4 := by
      have hz' : ‖z‖ < 2 := by simpa using hz
      have hw' : ‖w‖ < 2 := by simpa using hw
      linarith [norm_sub_le z w]
    have h4 := section3_le_four_mul_rpow (norm_nonneg (z - w)) hzw
      (by exact_mod_cast hβ0) (by exact_mod_cast hβ1)
    calc |φ (ξ + r • z) - φ (ξ + r • w)| ≤
        a * (r ^ (β : ℝ) * ‖z - w‖ ^ (β : ℝ)) + L * (r * ‖z - w‖) := h1
      _ ≤ a * (r ^ (β : ℝ) * ‖z - w‖ ^ (β : ℝ)) + L * (r * (4 * ‖z - w‖ ^ (β : ℝ))) := by
        gcongr
        exact h4
      _ = (a * r ^ (β : ℝ) + 4 * L * r) * ‖z - w‖ ^ (β : ℝ) := by ring

/-- The rescaled sup + β-seminorm of one normalized datum `g̃ᵢ` on `B(0, 2)`, given a real
β-Hölder constant `a` of `gᵢ` on a set containing the `2r` patch. -/
theorem section3_affine_data_rescaled_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (ε γ A₀ B₀ : ℝ) (hγ : 0 ≤ γ)
    (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (hsubR : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R) (hsubS : Metric.ball ξ (2 * r) ⊆ S)
    (i : Fin 2) (a : ℝ) (ha : 0 ≤ a)
    (hgi : ∀ x ∈ S, ∀ y ∈ S, |g i x - g i y| ≤ a * ‖x - y‖ ^ (β : ℝ))
    (gt : EuclideanSpace ℝ (Fin d) → ℝ)
    (hgt : ∀ t, gt t = g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)))
    (hzero : gt ξ = 0) :
    section3SupNorm (Metric.ball 0 2) (fun z => gt (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt (ξ + r • z)) ≤
      ENNReal.ofReal (3 * a * r ^ (β : ℝ) + 6 * ((1 + γ) * |A₀| * c₂) * r) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 + γ) * |A₀| * c₂ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hinc : ∀ t ∈ Metric.ball ξ (2 * r), ∀ t' ∈ Metric.ball ξ (2 * r),
      |gt t - gt t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + L * ‖t - t'‖ := by
    intro t ht t' ht'
    rw [hgt t, hgt t']
    refine (section3_affine_data_corr_sub_le hg hc₂ g ε γ A₀ B₀ hγ i (hsubR ht)
      (hsubR ht')).trans ?_
    have := hgi t (hsubS ht) t' (hsubS ht')
    rw [hL]
    linarith
  obtain ⟨hsup, hsemi⟩ :=
    section3_rescaled_patch_bounds β hβ0 hβ1 gt ξ r a L hr ha hL0 hzero hinc
  have h2r : (2 * r) ^ (β : ℝ) ≤ 2 * r ^ (β : ℝ) :=
    section3_mul_rpow_le (by norm_num) hr.le β.2 (by exact_mod_cast hβ1)
  have hrβ : 0 ≤ r ^ (β : ℝ) := Real.rpow_nonneg hr.le _
  rw [← hL]
  calc _ ≤ ENNReal.ofReal (a * (2 * r) ^ (β : ℝ) + L * (2 * r)) +
        ENNReal.ofReal (a * r ^ (β : ℝ) + 4 * L * r) := add_le_add hsup hsemi
    _ = ENNReal.ofReal (a * (2 * r) ^ (β : ℝ) + L * (2 * r) +
        (a * r ^ (β : ℝ) + 4 * L * r)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (3 * a * r ^ (β : ℝ) + 6 * L * r) := by
      apply ENNReal.ofReal_le_ofReal
      linarith [mul_le_mul_of_nonneg_left h2r ha]

end PaperFormalization.Internal
