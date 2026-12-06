module

public import PaperFormalization.Internal.Section7MainStatementsBranch
public import PaperFormalization.Internal.Section7MainCritArith
public import PaperFormalization.Internal.Section7MainSuperChain

/-! # Section7MainCritChain

The one-dimensional chain of the critical case of Theorem 1.2 (`γ = 1`) at one gap `ε`: rescaling (`ε′ = ε/R²`,
`s′ = Rs`), the first mode `V₁` and its extraction, the very weak to integrated step, the explicit logarithmic solution
(`|Rs₁| ≤ RC ≤ K₀C(1+R)³`) and the critical one-dimensional step
(`s₀ = R Σ 1/(1+kᵢ) ≤ Rs₁`) give a point `σ` with `|σ| = √ε′` and `|V(Rσ)| ≥ (c₀c₃/2) √ε |log ε|`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- `|R s₁| ≤ K₀ (C (1+R)³)` from `‖s‖ ≤ C`, `0 < R ≤ 1`, `1 ≤ K₀`. -/
theorem section7_crit_s1_bound (n : ℕ) (hn : 2 ≤ n) (R C K₀ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hC : 0 < C) (hK₀ : 1 ≤ K₀) (s : EuclideanSpace ℝ (Fin (n - 1))) (hsn : ‖s‖ ≤ C) :
    |(R • s) (t7j1 n hn)| ≤ K₀ * (C * (1 + R) ^ 3) := by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR]
  have h1 : |s (t7j1 n hn)| ≤ C := by
    have h := PiLp.norm_apply_le s (t7j1 n hn)
    rw [Real.norm_eq_abs] at h
    exact h.trans hsn
  have h2 : (1 : ℝ) ≤ (1 + R) ^ 3 := one_le_pow₀ (by linarith)
  have h3 : C ≤ C * (1 + R) ^ 3 := le_mul_of_one_le_right hC.le h2
  have h4 : C * (1 + R) ^ 3 ≤ K₀ * (C * (1 + R) ^ 3) :=
    le_mul_of_one_le_left (by positivity) hK₀
  have h5 : R * |s (t7j1 n hn)| ≤ C := by
    calc R * |s (t7j1 n hn)| ≤ 1 * C :=
          mul_le_mul hR1 h1 (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  linarith

/-- The CRIT chain at one `ε` (constants fixed before `ε`). -/
theorem section7_crit_chain (hRES : t7_rescale_statement) (hVW : t7_vw_to_int_statement)
    (n : ℕ) (hn : 2 ≤ n) (k : Fin 2 → ℝ) (R C β K₀ c₀ C₂ c₃ ε₀' : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hC : 0 < C) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hc₃ : 0 < c₃)
    (hproj : ∀ (ε γ C β κ : ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1)))
      (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      t7_reduced_pkg n hn 1 ε γ C β κ s b V hε hγ →
      ∃ (V₁ A H : ℝ → ℝ), t7_radial_vw n 1 ε γ (K₀ * C) β (s (t7j1 n hn)) V₁ A H ∧
        (b (t7j1 n hn) ≤ 0 → ∀ r ∈ Set.Ioo (0 : ℝ) 1, κ * r ≤ V₁ r) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = r ∧ c₀ * |V₁ r| ≤ |V t|))
    (hode : ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (V A H : ℝ → ℝ) (s₁ : ℝ), |s₁| ≤ K₀ * (C * (1 + R) ^ 3) →
      t7_radial_int n 1 ε 1 (K₀ * (C * (1 + R) ^ 3)) β s₁ V A H →
      ∃ C₁ : ℝ, |C₁| ≤ C₂ ∧ ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
        |V r - C₁ * r - s₁ / (2 * ((n : ℝ) + 1)) * r * (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2))| ≤
          C₂ * r ^ (1 + β))
    (hs34 : ∀ (ε : ℝ), 0 < ε → ε < ε₀' →
      ∀ (V : ℝ → ℝ) (s₁ C₁ : ℝ), R * ∑ i, 1 / (1 + k i) ≤ s₁ → |C₁| ≤ C₂ →
      (∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
        |V r - C₁ * r - s₁ / (2 * ((n : ℝ) + 1)) * r * (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2))| ≤
          C₂ * r ^ (1 + β)) →
      c₃ * Real.sqrt ε * |Real.log ε| ≤ V (Real.sqrt ε))
    (ε : ℝ) (hε : 0 < ε) (h4 : ε / R ^ 2 < 1 / 4) (hε₀' : ε / R ^ 2 < ε₀') (hR4 : ε < R ^ 4)
    (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1)))
    (hpkg : t7_reduced_pkg n hn R ε 1 C β 1 s b V hε one_pos) (hsn : ‖s‖ ≤ C)
    (hsum : (∑ i, 1 / (1 + k i)) ≤ s (t7j1 n hn)) :
    ∃ σ : EuclideanSpace ℝ (Fin (n - 1)), ‖σ‖ = Real.sqrt (ε / R ^ 2) ∧
      c₀ * c₃ / 2 * (Real.sqrt ε * |Real.log ε|) ≤ |V (R • σ)| := by
  have hεR : 0 < ε / R ^ 2 := div_pos hε (pow_pos hR 2)
  have hpkg' := hRES n hn R ε 1 C β 1 s b V hε one_pos hεR hpkg
  obtain ⟨V₁, A, H, hvw, -, hext⟩ := hproj (ε / R ^ 2) 1 (C * (1 + R) ^ 3) β (R * 1) (R • s)
    (R • b) (fun σ => V (R • σ)) hεR one_pos hpkg'
  have hint := hVW n hn 1 (ε / R ^ 2) 1 (K₀ * (C * (1 + R) ^ 3)) β ((R • s) (t7j1 n hn)) V₁ A H
    one_pos hεR one_pos hvw
  obtain ⟨C₁, hC₁, hbd⟩ := hode (ε / R ^ 2) hεR h4 V₁ A H _
    (section7_crit_s1_bound n hn R C K₀ hR hR1 hC hK₀ s hsn) hint
  have hs0 : R * ∑ i, 1 / (1 + k i) ≤ (R • s) (t7j1 n hn) := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hsum hR.le
  have hlow := hs34 (ε / R ^ 2) hεR hε₀' V₁ _ C₁ hs0 hC₁ hbd
  have hsq : Real.sqrt (ε / R ^ 2) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have e : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [e]
    exact h4
  have hr : Real.sqrt (ε / R ^ 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 hεR, by linarith⟩
  obtain ⟨σ, hσ, hcσ⟩ := hext _ hr
  exact ⟨σ, hσ, section7_crit_fibre_lower R c₀ c₃ ε _ _ hR hR1 hε hR4 hc₀ hc₃ hlow hcσ⟩

end PaperFormalization.Internal

end
