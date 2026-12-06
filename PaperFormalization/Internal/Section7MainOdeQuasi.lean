module

public import PaperFormalization.Internal.Section7MainStatementsRadial

/-! # Theorem 1.2, supercritical radial ODE: quasi-monotonicity of `h(r)/r` (Section7MainOdeQuasi)

`0 < α < 1` for `γ > 1`, and `h(r) s ≤ K h(s) r` for `0 < s ≤ r ≤ 1/2`, uniformly
in `ε ∈ (0, 1/4)`, from the frozen two-sided bounds (`radial_ode_bounds_statement`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_alpha_mem (n : ℕ) (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ) :
    0 < t7alpha n γ ∧ t7alpha n γ < 1 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ0 : 0 < γ := by linarith
  have h2γ : 0 < 2 / γ := by positivity
  have h2γ1 : 2 / γ < 2 := by rw [div_lt_iff₀ hγ0]; linarith
  constructor
  · show 0 < (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    have : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith
    linarith
  · show (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2 < 1
    have : Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) < (n : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- `(4√ε)^{α−1} ≤ ε^{(α−1)/2}` for `α ≤ 1`. -/
theorem section7_ode_t0_rpow_le {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ 1) :
    (4 * Real.sqrt ε) ^ (α - 1) ≤ ε ^ ((α - 1) / 2) := by
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hε.le]
  have h4 : (4 : ℝ) ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hE : 0 < ε ^ (1 / 2 * (α - 1)) := Real.rpow_pos_of_pos hε _
  rw [show (α - 1) / 2 = 1 / 2 * (α - 1) by ring]
  nlinarith

theorem section7_ode_quasi (hODEB : radial_ode_bounds_statement) (n : ℕ) (hn : 2 ≤ n)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ h : ℝ → ℝ, t7_ode_normalized n ε γ h →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), r < h r ∧ h r < r ^ t7alpha n γ) →
      ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ 1 / 2 → h r * s ≤ K * (h s * r) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := hODEB n hn
  obtain ⟨hα0, hα1⟩ := section7_ode_alpha_mem n hn hγ
  have h2α : 1 < (2 : ℝ) ^ t7alpha n γ := Real.one_lt_rpow (by norm_num) hα0
  have hcα : 0 < (2 : ℝ) ^ (t7alpha n γ - 1) * (1 - 1 / (2 : ℝ) ^ t7alpha n γ) := by
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have : 1 / (2 : ℝ) ^ t7alpha n γ < 1 := by rw [div_lt_one (by positivity)]; exact h2α
    linarith
  refine ⟨max (max 1 (C₂ / C₁))
    (max (1 / C₁) (1 / ((2 : ℝ) ^ (t7alpha n γ - 1) * (1 - 1 / (2 : ℝ) ^ t7alpha n γ)))),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro ε hε hε4 h hnorm hlu s r hs hsr hr
  set α := t7alpha n γ with hα
  set cα : ℝ := (2 : ℝ) ^ (α - 1) * (1 - 1 / (2 : ℝ) ^ α) with hcαdef
  set K := max (max 1 (C₂ / C₁)) (max (1 / C₁) (1 / cα)) with hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : C₂ / C₁ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : 1 / C₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK4 : 1 / cα ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm
  obtain ⟨hlow, htwo⟩ := hb ε hε γ hγ h hhc hhs hhL hh0 hhhalf
  have hlow' : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (2 : ℝ) ^ (α - 1) * max (x ^ α - (2 * Real.sqrt ε) ^ α) 0 < h x := hlow
  have htwo' : ∀ x ∈ Set.Ioo (0 : ℝ) (min (1 / 2) (4 * Real.sqrt ε)),
      C₁ * ε ^ ((α - 1) / 2) * x ≤ h x ∧ h x ≤ C₂ * ε ^ ((α - 1) / 2) * x := htwo hε4
  set E : ℝ := ε ^ ((α - 1) / 2) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hε _
  set t₀ : ℝ := 4 * Real.sqrt ε with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀E : t₀ ^ (α - 1) ≤ E := section7_ode_t0_rpow_le hε hα1.le
  have hhpos : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < h x := fun x hx =>
    lt_trans hx.1 (hlu x hx).1
  rcases eq_or_lt_of_le hr with hr2 | hr2
  · -- r = 1/2
    rw [hr2, hhhalf]
    rcases eq_or_lt_of_le (hsr.trans hr2.le) with hs2 | hs2
    · rw [hs2, hhhalf]; nlinarith
    · have := (hlu s ⟨hs, hs2⟩).1
      nlinarith [hhpos s ⟨hs, hs2⟩]
  have hrI : r ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_of_lt_of_le hs hsr, hr2⟩
  have hsI : s ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hs, lt_of_le_of_lt hsr hr2⟩
  have hr0 : 0 < r := hrI.1
  by_cases hrt : r < t₀
  · have hrm : r ∈ Set.Ioo (0 : ℝ) (min (1 / 2) t₀) := ⟨hr0, lt_min hr2 hrt⟩
    have hsm : s ∈ Set.Ioo (0 : ℝ) (min (1 / 2) t₀) := ⟨hs, lt_of_le_of_lt hsr (lt_min hr2 hrt)⟩
    have h1 := (htwo' r hrm).2
    have h2 := (htwo' s hsm).1
    calc h r * s ≤ C₂ * E * r * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ = C₂ / C₁ * (C₁ * E * s) * r := by field_simp
      _ ≤ C₂ / C₁ * h s * r := by gcongr
      _ ≤ K * (h s * r) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK2 (hhpos s hsI).le) hr0.le
  · have hrt : t₀ ≤ r := not_lt.mp hrt
    have hhr : h r < r ^ α := (hlu r hrI).2
    have hrα : r ^ α = r ^ (α - 1) * r := by
      rw [Real.rpow_sub_one (ne_of_gt hr0)]; field_simp
    have hra : r ^ (α - 1) ≤ t₀ ^ (α - 1) := Real.rpow_le_rpow_of_nonpos ht₀0 hrt (by linarith)
    by_cases hst : s < t₀
    · have hsm : s ∈ Set.Ioo (0 : ℝ) (min (1 / 2) t₀) := ⟨hs, lt_min hsI.2 hst⟩
      have h2 := (htwo' s hsm).1
      calc h r * s ≤ r ^ α * s := mul_le_mul_of_nonneg_right hhr.le hs.le
        _ = r ^ (α - 1) * r * s := by rw [hrα]
        _ ≤ E * r * s := by gcongr; exact hra.trans ht₀E
        _ = 1 / C₁ * (C₁ * E * s) * r := by field_simp
        _ ≤ 1 / C₁ * h s * r := by gcongr
        _ ≤ K * (h s * r) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK3 (hhpos s hsI).le) hr0.le
    · have hst : t₀ ≤ s := not_lt.mp hst
      have hsα : s ^ α = s ^ (α - 1) * s := by
        rw [Real.rpow_sub_one (ne_of_gt hs)]; field_simp
      have hrs : r ^ (α - 1) ≤ s ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hs hsr (by linarith)
      have h2ε : (2 * Real.sqrt ε) ^ α * (2 : ℝ) ^ α ≤ s ^ α := by
        rw [← Real.mul_rpow (by positivity) (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
      have hcs : cα * s ^ α ≤ h s := by
        have hl := hlow' s hsI
        have hmax : s ^ α - (2 * Real.sqrt ε) ^ α ≤ max (s ^ α - (2 * Real.sqrt ε) ^ α) 0 :=
          le_max_left _ _
        have hdiv : (2 * Real.sqrt ε) ^ α ≤ s ^ α * (1 / (2 : ℝ) ^ α) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]; exact h2ε
        have h2pos : 0 < (2 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos (by norm_num) _
        calc cα * s ^ α = (2 : ℝ) ^ (α - 1) * (s ^ α - s ^ α * (1 / (2 : ℝ) ^ α)) := by
              rw [hcαdef]; ring
          _ ≤ (2 : ℝ) ^ (α - 1) * max (s ^ α - (2 * Real.sqrt ε) ^ α) 0 := by
              apply mul_le_mul_of_nonneg_left _ h2pos.le
              linarith
          _ ≤ h s := hl.le
      calc h r * s ≤ r ^ α * s := mul_le_mul_of_nonneg_right hhr.le hs.le
        _ = r ^ (α - 1) * r * s := by rw [hrα]
        _ ≤ s ^ (α - 1) * r * s := by gcongr
        _ = 1 / cα * (cα * s ^ α) * r := by rw [hsα]; field_simp
        _ ≤ 1 / cα * h s * r := by gcongr
        _ ≤ K * (h s * r) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK4 (hhpos s hsI).le) hr0.le

end PaperFormalization.Internal

end
