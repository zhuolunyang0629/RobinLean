module

public import PaperFormalization.Internal.Section7MainStatementsBranch

/-! # Section7MainSuperChain

The one-dimensional chain of the supercritical case of Theorem 1.2 (`γ > 1`) at one gap `ε`: rescaling (`ε′ = ε/R²`), the first
mode `V₁` (sign `V₁ ≥ R r`, extraction), the very weak to integrated step, the frozen radial ODE (`h`), the supercritical
radial ODE solution and the supercritical one-dimensional step give a point
`σ` with `|σ| = 4√ε′` and `|V(Rσ)| ≥ c₀ c₃ ε′^{α/2}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- `R · (a √(ε/R²)) = a √ε` for `R > 0`. -/
theorem section7_super_scale_sqrt (R ε a : ℝ) (hR : 0 < R) :
    R * (a * Real.sqrt (ε / R ^ 2)) = a * Real.sqrt ε := by
  rw [Real.sqrt_div' ε (sq_nonneg R), Real.sqrt_sq hR.le]
  have hR0 : R ≠ 0 := hR.ne'
  calc R * (a * (Real.sqrt ε / R)) = a * Real.sqrt ε * (R / R) := by ring
    _ = a * Real.sqrt ε := by rw [div_self hR0, mul_one]

/-- `4√(ε/R²) ∈ (0, 1)` for `0 < ε/R² < 1/16`. -/
theorem section7_super_four_sqrt_mem (ε' : ℝ) (hε' : 0 < ε') (h16 : ε' < 1 / 16) :
    4 * Real.sqrt ε' ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : Real.sqrt ε' < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have e : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
    rw [e]
    exact h16
  exact ⟨by positivity, by linarith⟩

/-- The SUPER chain at one `ε` (constants fixed before `ε`). -/
theorem section7_super_chain (hRES : t7_rescale_statement) (hVW : t7_vw_to_int_statement)
    (hRO : radial_ode_statement) (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 1 < γ) (hγ0 : 0 < γ)
    (R C β K₀ c₀ C₂ c₃ ε₀' : ℝ) (hR : 0 < R) (hc₀ : 0 < c₀)
    (hproj : ∀ (ε γ C β κ : ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1)))
      (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      t7_reduced_pkg n hn 1 ε γ C β κ s b V hε hγ →
      ∃ (V₁ A H : ℝ → ℝ), t7_radial_vw n 1 ε γ (K₀ * C) β (s (t7j1 n hn)) V₁ A H ∧
        (b (t7j1 n hn) ≤ 0 → ∀ r ∈ Set.Ioo (0 : ℝ) 1, κ * r ≤ V₁ r) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = r ∧ c₀ * |V₁ r| ≤ |V t|))
    (hode : ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 → ∀ (V A H : ℝ → ℝ),
      t7_radial_int n 1 ε γ (K₀ * (C * (1 + R) ^ 3)) β 0 V A H →
      ∀ h : ℝ → ℝ, t7_ode_normalized n ε γ h →
      ∃ C₁ : ℝ, ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), |V r - C₁ * h r| ≤ C₂ * r ^ (1 + min (t7alpha n γ) β))
    (hs34 : ∀ (ε : ℝ), 0 < ε → ε < ε₀' → ∀ (V h : ℝ → ℝ), t7_ode_normalized n ε γ h →
      (∃ C₁ : ℝ, ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), |V r - C₁ * h r| ≤ C₂ * r ^ (1 + min (t7alpha n γ) β)) →
      (∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), R * 1 * r ≤ V r) →
      c₃ * ε ^ (t7alpha n γ / 2) ≤ V (4 * Real.sqrt ε))
    (ε : ℝ) (hε : 0 < ε) (h16 : ε / R ^ 2 < 1 / 16) (hε₀' : ε / R ^ 2 < ε₀')
    (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1)))
    (hpkg : t7_reduced_pkg n hn R ε γ C β 1 s b V hε hγ0) (hs0 : s = 0)
    (hb1 : b (t7j1 n hn) ≤ 0) :
    ∃ σ : EuclideanSpace ℝ (Fin (n - 1)), ‖σ‖ = 4 * Real.sqrt (ε / R ^ 2) ∧
      c₀ * (c₃ * (ε / R ^ 2) ^ (t7alpha n γ / 2)) ≤ |V (R • σ)| := by
  have hεR : 0 < ε / R ^ 2 := div_pos hε (pow_pos hR 2)
  have hpkg' := hRES n hn R ε γ C β 1 s b V hε hγ0 hεR hpkg
  obtain ⟨V₁, A, H, hvw, hsign, hext⟩ := hproj (ε / R ^ 2) γ (C * (1 + R) ^ 3) β (R * 1) (R • s)
    (R • b) (fun σ => V (R • σ)) hεR hγ0 hpkg'
  have hint := hVW n hn 1 (ε / R ^ 2) γ (K₀ * (C * (1 + R) ^ 3)) β ((R • s) (t7j1 n hn)) V₁ A H
    one_pos hεR hγ0 hvw
  have hs1 : (R • s) (t7j1 n hn) = 0 := by rw [hs0, smul_zero, PiLp.zero_apply]
  rw [hs1] at hint
  obtain ⟨Ch, -, hh⟩ := hRO n hn (ε / R ^ 2) hεR
  obtain ⟨h, h1, h2, h3, h4, h5, -⟩ := hh γ hγ
  have hnorm : t7_ode_normalized n (ε / R ^ 2) γ h := by
    unfold t7_ode_normalized
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨C₁, hC₁⟩ := hode (ε / R ^ 2) hεR (by linarith) V₁ A H hint h hnorm
  have hb' : (R • b) (t7j1 n hn) ≤ 0 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le hb1
  have hlow := hs34 (ε / R ^ 2) hεR hε₀' V₁ h hnorm ⟨C₁, hC₁⟩
    (fun r hr => hsign hb' r ⟨hr.1, by linarith [hr.2]⟩)
  obtain ⟨σ, hσ, hcσ⟩ := hext _ (section7_super_four_sqrt_mem _ hεR h16)
  exact ⟨σ, hσ, le_trans (mul_le_mul_of_nonneg_left (hlow.trans (le_abs_self _)) hc₀.le) hcσ⟩

end PaperFormalization.Internal

end
