module

public import PaperFormalization.Internal.Section8E1Data
public import PaperFormalization.Internal.Section3NormUtil
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 8, the first estimate: the rescaled size of the variable normalized data

The variable normalized data vanish at the origin (not at the centre `ξ`); the origin lies within
`4r` of `ξ`, so the rescaled sup + β-seminorm on `B(0, 2)` is still `≤ C (r^β G + J)` (the datum
change costs `C r |A| ≤ C J / γ₀`). Also: finiteness of their Hölder norm on `ball 0 R`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal
open PaperFormalization.Section3
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- A mixed Hölder–Lipschitz increment bound on `ball 0 R` gives a finite Hölder norm. -/
theorem section8E1_holderNorm_lt_top {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {R : ℝ}
    (hR : 0 < R) (φ : EuclideanSpace ℝ (Fin d) → ℝ) {a L : ℝ} (ha0 : 0 ≤ a) (hL0 : 0 ≤ L)
    (hinc : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |φ t - φ t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + L * ‖t - t'‖) :
    section3HolderNorm β (Metric.ball 0 R) φ < (⊤ : ℝ≥0∞) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hK0 : 0 ≤ a * R ^ (β : ℝ) + L * R + |φ 0| := by positivity
  have hsup : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖φ t‖ ≤ a * R ^ (β : ℝ) + L * R + |φ 0| := by
    intro t ht
    have ht' : ‖t‖ < R := by simpa using ht
    have h1 := hinc t ht 0 h0
    rw [sub_zero] at h1
    have h2 : ‖t‖ ^ (β : ℝ) ≤ R ^ (β : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) ht'.le (NNReal.coe_nonneg β)
    have h3 : a * ‖t‖ ^ (β : ℝ) ≤ a * R ^ (β : ℝ) := mul_le_mul_of_nonneg_left h2 ha0
    have h4 : L * ‖t‖ ≤ L * R := mul_le_mul_of_nonneg_left ht'.le hL0
    rw [Real.norm_eq_abs]
    have h5 : |φ t| ≤ |φ t - φ 0| + |φ 0| := by
      have := abs_add_le (φ t - φ 0) (φ 0)
      simpa using this
    linarith
  have hloc : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, dist t t' < 1 →
      ‖φ t - φ t'‖ ≤ (a + L) * dist t t' ^ (β : ℝ) := by
    intro t ht t' ht' hdist
    rw [dist_eq_norm] at hdist ⊢
    have h1 := hinc t ht t' ht'
    have h2 : ‖t - t'‖ ≤ ‖t - t'‖ ^ (β : ℝ) :=
      Real.self_le_rpow_of_le_one (norm_nonneg (t - t')) hdist.le
        (show (β : ℝ) ≤ 1 by exact_mod_cast hβ1.le)
    rw [Real.norm_eq_abs]
    nlinarith
  have hsemi' := section3_holder_patch d ℝ β hβ0 hβ1.le (Metric.ball 0 R) φ 1 (a + L) _
    one_pos (by positivity) hK0 hsup hloc
  have hsup' : section3SupNorm (Metric.ball 0 R) φ ≤
      ENNReal.ofReal (a * R ^ (β : ℝ) + L * R + |φ 0|) :=
    (section3SupNorm_le_iff _ φ _ hK0).mpr hsup
  rw [section3HolderNorm_lt_top_iff]
  exact ⟨lt_of_le_of_lt hsup' ENNReal.ofReal_lt_top, lt_of_le_of_lt hsemi' ENNReal.ofReal_lt_top⟩

/-- Sup and β-seminorm on `B(0, 2)` of the rescaling `z ↦ φ (ξ + r z)` of a function vanishing at
the origin, with `‖ξ‖ ≤ 4r` and a mixed Hölder–Lipschitz increment bound on `B(ξ, 2r)`. -/
theorem section8E1_rescaled_bounds {d : ℕ} (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (r a L : ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hL : 0 ≤ L) (hξr : ‖ξ‖ ≤ 4 * r)
    (hφ0 : ∀ t ∈ Metric.ball ξ (2 * r), |φ t| ≤ a * ‖t‖ ^ (β : ℝ) + L * ‖t‖)
    (hφ : ∀ t ∈ Metric.ball ξ (2 * r), ∀ t' ∈ Metric.ball ξ (2 * r),
      |φ t - φ t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + L * ‖t - t'‖) :
    section3SupNorm (Metric.ball 0 2) (fun z => φ (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => φ (ξ + r • z)) ≤
      ENNReal.ofReal (7 * a * r ^ (β : ℝ) + 10 * L * r) := by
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
  have hrβ : 0 ≤ r ^ (β : ℝ) := Real.rpow_nonneg hr.le _
  have hsup : section3SupNorm (Metric.ball 0 2) (fun z => φ (ξ + r • z)) ≤
      ENNReal.ofReal (6 * a * r ^ (β : ℝ) + 6 * L * r) := by
    rw [section3SupNorm_le_iff _ _ _ (by positivity)]
    intro z hz
    have hz' : ‖z‖ < 2 := by simpa using hz
    have ht6 : ‖ξ + r • z‖ ≤ 6 * r := by
      calc ‖ξ + r • z‖ ≤ ‖ξ‖ + ‖r • z‖ := norm_add_le _ _
        _ = ‖ξ‖ + r * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ 6 * r := by nlinarith
    have h6 : (6 * r) ^ (β : ℝ) ≤ 6 * r ^ (β : ℝ) :=
      section3_mul_rpow_le (by norm_num) hr.le hβ' (by exact_mod_cast hβ1)
    have hp : ‖ξ + r • z‖ ^ (β : ℝ) ≤ (6 * r) ^ (β : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) ht6 hβ'
    show ‖φ (ξ + r • z)‖ ≤ _
    rw [Real.norm_eq_abs]
    calc |φ (ξ + r • z)| ≤ a * ‖ξ + r • z‖ ^ (β : ℝ) + L * ‖ξ + r • z‖ := hφ0 _ (hmem z hz)
      _ ≤ a * (6 * r ^ (β : ℝ)) + L * (6 * r) :=
        add_le_add (mul_le_mul_of_nonneg_left (hp.trans h6) ha)
          (mul_le_mul_of_nonneg_left ht6 hL)
      _ = 6 * a * r ^ (β : ℝ) + 6 * L * r := by ring
  have hsemi : section3HolderSeminorm β (Metric.ball 0 2) (fun z => φ (ξ + r • z)) ≤
      ENNReal.ofReal (a * r ^ (β : ℝ) + 4 * L * r) := by
    have hB : 0 ≤ a * r ^ (β : ℝ) + 4 * L * r := by positivity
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
  calc _ ≤ ENNReal.ofReal (6 * a * r ^ (β : ℝ) + 6 * L * r) +
        ENNReal.ofReal (a * r ^ (β : ℝ) + 4 * L * r) := add_le_add hsup hsemi
    _ = ENNReal.ofReal (6 * a * r ^ (β : ℝ) + 6 * L * r + (a * r ^ (β : ℝ) + 4 * L * r)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (7 * a * r ^ (β : ℝ) + 10 * L * r) := by
      apply ENNReal.ofReal_le_ofReal
      linarith

/-- The rescaled sup + β-seminorm on `B(0, 2)` of the variable normalized data (the variable
analogue of a clause of the constant-`γ` first estimate). -/
theorem section8E1_datum_patch {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {R c₁ c₂ γ₀ Λ ε A B r CA : ℝ} {h Γ g gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} {G J : ℝ≥0∞}
    (hR : 0 < R) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    (hg : section3_graph_geometry R c₁ c₂ h) (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (hgt : ∀ i t, gt i t = g i t - B - A * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        Γ i t * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)))
    (hzero : ∀ i, gt i 0 = 0) (hAΔ : 2 * γ₀ * |A| ≤ |g 0 0 - g 1 0|)
    (hr : 0 < r) (hξr : ‖ξ‖ ≤ 4 * r) (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S) (hballS : Metric.ball ξ (2 * r) ⊆ S)
    (hC7 : 7 ≤ CA) (hCK : 5 * (c₂ + Λ + Λ * c₂) / γ₀ ≤ CA)
    (hG : G = section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1))
    (hJ : J = ENNReal.ofReal (r * |g 0 0 - g 1 0|)) :
    ∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) := by
  have hρ0 : 0 < r ^ (β : ℝ) := Real.rpow_pos_of_pos hr _
  have hCA0 : 0 < CA := by linarith
  by_cases hGtop : G = ⊤
  · intro i
    rw [hGtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hρ0).ne', top_add,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hCA0).ne']
    exact le_top
  rw [hG] at hGtop
  obtain ⟨hG0, hG1⟩ := ENNReal.add_ne_top.1 hGtop
  obtain ⟨a₀, ha₀, ha₀eq⟩ : ∃ a : ℝ, 0 ≤ a ∧ section3HolderSeminorm β S (g 0) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hG0).symm⟩
  obtain ⟨a₁, ha₁, ha₁eq⟩ : ∃ a : ℝ, 0 ≤ a ∧ section3HolderSeminorm β S (g 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hG1).symm⟩
  have hGeq : G = ENNReal.ofReal (a₀ + a₁) := by
    rw [hG, ha₀eq, ha₁eq, ENNReal.ofReal_add ha₀ ha₁]
  have hsel : ∀ i : Fin 2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ a₀ + a₁ ∧
      ∀ x ∈ S, ∀ y ∈ S, |g i x - g i y| ≤ a * ‖x - y‖ ^ (β : ℝ) :=
    Fin.forall_fin_two.2 ⟨⟨a₀, ha₀, by linarith only [ha₁],
        section3_holder_pairs_of_le β S (g 0) a₀ ha₀ ha₀eq.le⟩,
      ⟨a₁, ha₁, by linarith only [ha₀], section3_holder_pairs_of_le β S (g 1) a₁ ha₁ ha₁eq.le⟩⟩
  have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hΛ : 0 ≤ Λ := (hγ₀.trans_le ((hΓ 0).1 0 h0R).1).le.trans ((hΓ 0).1 0 h0R).2
  have hK0 : 0 ≤ c₂ + Λ + Λ * c₂ := by positivity
  have hL0 : 0 ≤ |A| * (c₂ + Λ + Λ * c₂) := by positivity
  intro i
  obtain ⟨a, ha, haG, hpair⟩ := hsel i
  have hinc : ∀ t, t ∈ Metric.ball 0 R → t ∈ S → ∀ t', t' ∈ Metric.ball 0 R → t' ∈ S →
      |gt i t - gt i t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + |A| * (c₂ + Λ + Λ * c₂) * ‖t - t'‖ := by
    intro t htR htS t' ht'R ht'S
    rw [hgt i t, hgt i t']
    have h1 := section8E1_datum_sub_le (g := g) hg hc₂ hγ₀ hΓ ε A B i htR ht'R
    have h2 := hpair t htS t' ht'S
    linarith
  have hφ0 : ∀ t ∈ Metric.ball ξ (2 * r),
      |gt i t| ≤ a * ‖t‖ ^ (β : ℝ) + |A| * (c₂ + Λ + Λ * c₂) * ‖t‖ := by
    intro t ht
    have := hinc t (hball ht) (hballS ht) 0 h0R h0S
    simpa only [hzero i, sub_zero] using this
  have hb := section8E1_rescaled_bounds β hβ0 hβ1.le (gt i) ξ r a _ hr ha hL0 hξr hφ0
    (fun t ht t' ht' => hinc t (hball ht) (hballS ht) t' (hball ht') (hballS ht'))
  refine hb.trans ?_
  rw [hGeq, hJ, ← ENNReal.ofReal_mul hρ0.le,
    ← ENNReal.ofReal_add (mul_nonneg hρ0.le (add_nonneg ha₀ ha₁))
      (mul_nonneg hr.le (abs_nonneg _)), ← ENNReal.ofReal_mul hCA0.le]
  apply ENNReal.ofReal_le_ofReal
  have e1 : 7 * a * r ^ (β : ℝ) ≤ CA * (r ^ (β : ℝ) * (a₀ + a₁)) := by
    have h7 : 7 * a ≤ CA * (a₀ + a₁) :=
      (mul_le_mul_of_nonneg_left haG (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hC7 (add_nonneg ha₀ ha₁))
    calc 7 * a * r ^ (β : ℝ) ≤ CA * (a₀ + a₁) * r ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right h7 hρ0.le
      _ = CA * (r ^ (β : ℝ) * (a₀ + a₁)) := by ring
  have hK' : 5 * (c₂ + Λ + Λ * c₂) ≤ CA * γ₀ := by rwa [div_le_iff₀ hγ₀] at hCK
  have e2 : 10 * (|A| * (c₂ + Λ + Λ * c₂)) * r ≤ CA * (r * |g 0 0 - g 1 0|) := by
    calc 10 * (|A| * (c₂ + Λ + Λ * c₂)) * r = 5 * (c₂ + Λ + Λ * c₂) * (2 * |A|) * r := by ring
      _ ≤ CA * γ₀ * (2 * |A|) * r := by gcongr
      _ = CA * (2 * γ₀ * |A|) * r := by ring
      _ ≤ CA * |g 0 0 - g 1 0| * r := by gcongr
      _ = CA * (r * |g 0 0 - g 1 0|) := by ring
  linarith

end PaperFormalization.Internal

end
