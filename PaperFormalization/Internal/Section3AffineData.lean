module

public import PaperFormalization.Internal.Section3PlanStatementsD
import PaperFormalization.Internal.Section3PatchGeometry
import PaperFormalization.Internal.Section3AffineDataCore
import PaperFormalization.Internal.Section3AffineDataTail
import PaperFormalization.Internal.Section3AffineEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 3 normalized affine data

Proof of `section3_affine_data_statement`: the instance lemma with every `let` of the
statement replaced by a variable and its defining equation, and the theorem itself. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The normalized affine data for one instance, with every `let` of the statement replaced by a variable and its
defining equation. -/
theorem section3_affine_data_of_eq {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {γ₀ R c₁ c₂ Ce M KA C₄ C₅ C : ℝ} (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hCe : 0 < Ce)
    (hest : ∀ (ε γ : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin d)),
      0 < ε → γ₀ ≤ γ → section3_graph_geometry R c₁ c₂ h →
      ξ ∈ Metric.ball 0 R → g 1 ξ = -g 0 ξ →
      let p := ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
      let q := -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
      let A := (g 0 ξ - g 1 ξ) / (p - q)
      let B := (p * g 1 ξ - q * g 0 ξ) / (p - q)
      |A| ≤ Ce * |g 0 ξ| ∧ |B| ≤ Ce * ‖ξ‖ ^ 2 * |g 0 ξ|)
    (hM : M = Real.sqrt (1 + c₂ ^ 2)) (hKA : KA = M / (2 * γ₀) + M / 2)
    (hC₄ : C₄ = 8 * Ce + M / (2 * γ₀) * (8 + 72 * c₂))
    (hC₅ : C₅ = 3 + 6 * c₂ * KA * (1 + 2 * R)) (hC0 : 0 < C)
    (hC₃C : M / 2 ≤ C) (hC₄C : C₄ ≤ C) (hC₅C : C₅ ≤ C) (hC₆C : 1 + 2 * R ≤ C)
    (hC₇C : 2 ≤ C)
    {ε γ : ℝ} {h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hγ : γ₀ ≤ γ) (hg : section3_graph_geometry R c₁ c₂ h)
    (hξ : ξ ∈ Metric.ball 0 R)
    {r : ℝ} (hr : r = section3Scale ε ξ) (hlegal : ‖ξ‖ + 2 * r ≤ R)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S = section3DatumPatch R ξ (4 * r))
    {G J : ℝ≥0∞}
    (hG : G = section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1))
    (hJ : J = ENNReal.ofReal (r * |g 0 0 - g 1 0|))
    {m p q A₀ B₀ : ℝ} (hm : m = (g 0 ξ + g 1 ξ) / 2)
    (hp : p = ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2))
    (hq : q = -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2))
    (hA : A₀ = (g 0 ξ - g 1 ξ) / (p - q))
    (hB : B₀ = m + (p * (g 1 ξ - m) - q * (g 0 ξ - m)) / (p - q))
    {gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgt : ∀ i t, gt i t = g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) :
    0 < p - q ∧
    (∀ i, gt i ξ = 0) ∧
    γ * |A₀| ≤ C * |g 0 ξ - g 1 ξ| ∧
    (∀ t ∈ Metric.ball ξ (2 * r), ∀ s : ℝ, |s| ≤ ε / 2 + |h 0 t| + |h 1 t| →
      |B₀ - m + A₀ * s| ≤ C * r ^ 2 * |g 0 ξ - g 1 ξ|) ∧
    (∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J)) ∧
    ENNReal.ofReal (r * |g 0 ξ - g 1 ξ|) ≤
      ENNReal.ofReal C * (J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
    ENNReal.ofReal |m - (g 0 0 + g 1 0) / 2| ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G) := by
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hb := section3_scale_basic (R := R) (ξ := ξ) hε
  rw [← hr] at hb
  obtain ⟨hrpos, -, hξr, hε16, hrR⟩ := hb hlegal
  have hsubR : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R := fun t ht =>
    (section3_patch_point hξr hlegal ht).2.1
  have hsubS : Metric.ball ξ (2 * r) ⊆ S := by
    intro t ht
    rw [hS]
    refine ⟨hsubR ht, Metric.mem_closedBall.2 ?_⟩
    have : dist t ξ < 2 * r := ht
    linarith only [this, hrpos]
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := by
    rw [hS]
    refine ⟨Metric.mem_ball_self hR, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    exact hξr
  have hM0 : 0 < M := by rw [hM]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨hpq0, hzero, hγA, hAle⟩ :=
    section3_affine_data_centre hγ₀ hc₁ hc₂ hM hε hγ hg hξ hp hq hA hB hgt
  have hBm := section3_affine_data_Bm hest hε hγ hg hξ hm hp hq hB
  have hξ16 : ‖ξ‖ ^ 2 ≤ 16 * r ^ 2 := by
    calc ‖ξ‖ ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξr 2
      _ = 16 * r ^ 2 := by ring
  have hLA : (1 + γ) * |A₀| ≤ KA * |g 0 ξ - g 1 ξ| := by
    calc (1 + γ) * |A₀| = |A₀| + γ * |A₀| := by ring
      _ ≤ M / (2 * γ₀) * |g 0 ξ - g 1 ξ| + M / 2 * |g 0 ξ - g 1 ξ| := add_le_add hAle hγA
      _ = KA * |g 0 ξ - g 1 ξ| := by rw [hKA]; ring
  have hKA0 : 0 ≤ KA := by rw [hKA]; positivity
  have hc4 := section3_affine_data_clause4 hCe hM0 hγ₀ hc₂ hC₄ hC₄C hg hξr hε16 hlegal hξ16
    hBm hAle (abs_nonneg _)
  obtain ⟨h5, h6, h7⟩ := section3_affine_data_tail hβ0 hβ1 hR hc₂ hKA0 hC0 hC₅ hC₅C hC₆C hC₇C
    hg hγpos.le hrpos hξr hrR hsubR hsubS h0S hLA hgt hzero hG hJ hm
  exact ⟨hpq0, hzero, hγA.trans (mul_le_mul_of_nonneg_right hC₃C (abs_nonneg _)), hc4, h5, h6,
    h7⟩

/-- Normalized affine data at the centre (`section3_affine_data_statement`). -/
theorem section3_affine_data : section3_affine_data_statement := by
  intro d β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨Ce, hCe, hest⟩ := section3_affine_estimates d γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.sqrt (1 + c₂ ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨KA, hKA⟩ : ∃ K : ℝ, K = M / (2 * γ₀) + M / 2 := ⟨_, rfl⟩
  have hKA0 : 0 < KA := by rw [hKA]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ K : ℝ, K = 8 * Ce + M / (2 * γ₀) * (8 + 72 * c₂) := ⟨_, rfl⟩
  have hC₄0 : 0 < C₄ := by rw [hC₄]; positivity
  obtain ⟨C₅, hC₅⟩ : ∃ K : ℝ, K = 3 + 6 * c₂ * KA * (1 + 2 * R) := ⟨_, rfl⟩
  have hC₅0 : 0 < C₅ := by rw [hC₅]; positivity
  obtain ⟨C, hC⟩ : ∃ K : ℝ, K = M / 2 + C₄ + C₅ + (1 + 2 * R) + 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  have hC₃C : M / 2 ≤ C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  have hC₄C : C₄ ≤ C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  have hC₅C : C₅ ≤ C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  have hC₆C : 1 + 2 * R ≤ C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  have hC₇C : 2 ≤ C := by rw [hC]; linarith only [hM0, hC₄0, hC₅0, hR]
  refine ⟨C, hC0, ?_⟩
  intro ε γ h g ξ hε hγ hg hξ _hfin r hlegal S G J m p q A₀ B₀ gt
  exact section3_affine_data_of_eq hβ0 hβ1 hγ₀ hR hc₁ hc₂ hCe hest hM hKA hC₄ hC₅ hC0 hC₃C
    hC₄C hC₅C hC₆C hC₇C hε hγ hg hξ (r := r) rfl hlegal (S := S) rfl (G := G) (J := J) rfl rfl
    (m := m) (p := p) (q := q) (A₀ := A₀) (B₀ := B₀) rfl rfl rfl rfl rfl (gt := gt)
    (fun _ _ => rfl)

end PaperFormalization.Internal
