module

public import PaperFormalization.Internal.Section7MainStatementsRadial
public import PaperFormalization.Internal.Section7MainStep34Aux

/-! # Steps 3–4 (supercritical case) (Section7MainStep34Super)

`section7_t7_step34_super: t7_step34_super_statement`. Pure real analysis on top of the two ODE interface
hypotheses: uniqueness (`radial_ode_statement`) gives `r ≤ h ≤ r^α` for the normalized `h`, and
`radial_ode_bounds_statement` gives the lower barrier `2^{α-1}(r^α − (2√ε)^α) < h(r)`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

theorem section7_step34_alpha_pos (n : ℕ) (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ) :
    0 < t7alpha n γ := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 0 < 2 / γ := by positivity
  have h1 : ((n : ℝ) - 1) < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  unfold t7alpha
  linarith

theorem section7_step34_alpha_lt_one (n : ℕ) (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ) :
    t7alpha n γ < 1 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 2 / γ < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have h1 : Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) < (n : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  unfold t7alpha
  linarith

/-- On `(0, 1/2]`, `r ≤ h r ≤ r^α` for the normalized solution (from uniqueness in `radial_ode_statement`). -/
theorem section7_step34_h_bounds (RO : radial_ode_statement) (n : ℕ) (hn : 2 ≤ n) {γ : ℝ}
    (hγ : 1 < γ) {ε : ℝ} (hε : 0 < ε) {h : ℝ → ℝ} (hnorm : t7_ode_normalized n ε γ h) :
    ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), r ≤ h r ∧ h r ≤ r ^ t7alpha n γ := by
  obtain ⟨hcont, hsm, hL, h0, hhalf⟩ := hnorm
  obtain ⟨Cε, -, hRO⟩ := RO n hn ε hε
  obtain ⟨h', -, -, -, -, -, huniq, hbd, -⟩ := hRO γ hγ
  have heq : Set.EqOn h h' (Set.Icc 0 (1 / 2 : ℝ)) := huniq h hcont hsm hL h0 hhalf
  have hα1 := section7_step34_alpha_lt_one n hn hγ
  intro r hr
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · subst h1
    refine ⟨hhalf.ge, ?_⟩
    rw [hhalf]
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ t7alpha n γ :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1.le
  · have hb := hbd r ⟨hr.1, h1⟩
    rw [heq ⟨hr.1.le, hr.2⟩]
    exact ⟨hb.1.le, (hb.2.trans_le (min_le_right _ _)).le⟩

/-- Steps 3–4 (supercritical case): Steps 3 and 4 of the supercritical case. -/
theorem section7_t7_step34_super : t7_step34_super_statement := by
  intro RO RB n hn γ hγ C₂ m κ hC₂ hm hκ
  obtain ⟨K₁, K₂, -, -, hB⟩ := RB n hn
  have hα0 := section7_step34_alpha_pos n hn hγ
  have hα1 := section7_step34_alpha_lt_one n hn hγ
  set α := t7alpha n γ with hαdef
  set r₀ : ℝ := min (1 / 2) ((κ / 2 / C₂) ^ m⁻¹) with hr₀def
  have hr₀pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr₀mem : r₀ ∈ Set.Ioc 0 (1 / 2 : ℝ) := ⟨hr₀pos, min_le_left _ _⟩
  have hsmall0 : C₂ * r₀ ^ m ≤ κ / 2 :=
    section7_step34_pow_le (by positivity) hC₂ hm hr₀pos.le (min_le_right _ _)
  set cs : ℝ := κ / 2 * r₀ ^ (1 - α) with hcsdef
  have hcs : 0 < cs := by positivity
  set ρ₁ : ℝ := (cs / 2 / C₂) ^ m⁻¹ with hρ₁def
  have hρ₁ : 0 < ρ₁ := Real.rpow_pos_of_pos (by positivity) _
  have hdiff : 0 < (4 : ℝ) ^ α - (2 : ℝ) ^ α := by
    have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4) hα0
    linarith
  refine ⟨min (1 / 64) ((ρ₁ / 4) ^ 2), cs / 2 * ((2 : ℝ) ^ (α - 1) * ((4 : ℝ) ^ α - (2 : ℝ) ^ α)),
    lt_min (by norm_num) (by positivity), by positivity, ?_⟩
  intro ε hε hεε₀ V h hnorm ⟨C₁, hC⟩ hV
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hεε₀ (min_le_left _ _)
  have hερ : ε < (ρ₁ / 4) ^ 2 := lt_of_lt_of_le hεε₀ (min_le_right _ _)
  have hbnd := section7_step34_h_bounds RO n hn hγ hε hnorm
  have hC1 : cs ≤ C₁ :=
    section7_step34_C1_lower hr₀pos hκ (hbnd r₀ hr₀mem).1 (hbnd r₀ hr₀mem).2 (hC r₀ hr₀mem)
      (hV r₀ hr₀mem) hsmall0
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs8 : Real.sqrt ε < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hr4 : 0 < 4 * Real.sqrt ε := by positivity
  have hr4lt : 4 * Real.sqrt ε < 1 / 2 := by linarith
  have hr4mem : 4 * Real.sqrt ε ∈ Set.Ioc 0 (1 / 2 : ℝ) := ⟨hr4, hr4lt.le⟩
  have hsρ : Real.sqrt ε ≤ ρ₁ / 4 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hερ.le⟩
  have hsmall1 : C₂ * (4 * Real.sqrt ε) ^ m ≤ cs / 2 :=
    section7_step34_pow_le (by positivity) hC₂ hm hr4.le (by linarith)
  have hval := section7_step34_value hr4 hcs.le hC1 (hbnd _ hr4mem).1 hsmall1 (hC _ hr4mem)
  obtain ⟨hcont, hsm, hL, h0, hhalf⟩ := hnorm
  have hlow : (2 : ℝ) ^ (α - 1) * max ((4 * Real.sqrt ε) ^ α - (2 * Real.sqrt ε) ^ α) 0 <
      h (4 * Real.sqrt ε) :=
    (hB ε hε γ hγ h hcont hsm hL h0 hhalf).1 _ ⟨hr4, hr4lt⟩
  have hmax : ((4 : ℝ) ^ α - (2 : ℝ) ^ α) * ε ^ (α / 2) ≤
      max ((4 * Real.sqrt ε) ^ α - (2 * Real.sqrt ε) ^ α) 0 := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [section7_step34_rpow_sqrt α (by norm_num) hε.le,
      section7_step34_rpow_sqrt α (by norm_num) hε.le]
    ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos (by norm_num) _
  calc cs / 2 * ((2 : ℝ) ^ (α - 1) * ((4 : ℝ) ^ α - (2 : ℝ) ^ α)) * ε ^ (α / 2)
      = cs / 2 * ((2 : ℝ) ^ (α - 1) * (((4 : ℝ) ^ α - (2 : ℝ) ^ α) * ε ^ (α / 2))) := by ring
    _ ≤ cs / 2 * ((2 : ℝ) ^ (α - 1) *
          max ((4 * Real.sqrt ε) ^ α - (2 * Real.sqrt ε) ^ α) 0) := by gcongr
    _ ≤ cs / 2 * h (4 * Real.sqrt ε) := by gcongr
    _ ≤ V (4 * Real.sqrt ε) := hval

end PaperFormalization.Internal

end
