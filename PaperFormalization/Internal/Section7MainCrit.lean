module

public import PaperFormalization.Internal.Section7MainStatementsBranch
public import PaperFormalization.Internal.Section7MainCritArith
public import PaperFormalization.Internal.Section7MainSuperPath
public import PaperFormalization.Internal.Section7MainSuperChain
public import PaperFormalization.Internal.Section7MainCritChain

/-! # Section7MainCrit

the critical assembly of Theorem 1.2 (γ = 1, μ = 1): constants `R, C, β, ε₁` (the setup step), `K₀, c₀` (the first-mode projection), `C₂` (the critical radial ODE),
`ε₀′, c₃` (Steps 3–4 (critical case) with `s₀ = R Σ 1/(1+kᵢ)`), all before `ε`; for `ε < ε₀` the chain of `section7_crit_chain`
gives `σ`, `t = Rσ` with `|t| = √ε < R`; `b = 0` so the fibre link gives a gap point with `v = V(t)`, and
the pointwise sign bound and the path estimate give `sup_{Ω_{5√ε}} |∇v| ≥ (c₀c₃/20) |log ε|`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- `t = R • σ` with `|σ| = √(ε/R²)` has `|t| ≤ 4√ε`, and `t ∈ ball 0 R` when `ε/R² < 1/4`. -/
theorem section7_crit_point (n : ℕ) (R ε : ℝ) (hR : 0 < R)
    (h4 : ε / R ^ 2 < 1 / 4) (σ : EuclideanSpace ℝ (Fin (n - 1)))
    (hσ : ‖σ‖ = Real.sqrt (ε / R ^ 2)) :
    ‖R • σ‖ ≤ 4 * Real.sqrt ε ∧ R • σ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
  have e := section7_super_scale_sqrt R ε 1 hR
  rw [one_mul, one_mul] at e
  have hn : ‖R • σ‖ = Real.sqrt ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hσ, e]
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  refine ⟨by rw [hn]; linarith, ?_⟩
  rw [mem_ball_zero_iff, hn, ← e]
  have hsq : Real.sqrt (ε / R ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    linarith
  have h' := mul_lt_mul_of_pos_left hsq hR
  linarith

theorem section7_t7_crit_of_nodes : t7_crit_of_nodes_statement := by
  intro hSET hRES hPROJ hVW hODE hS34 hPATH hSIGN hLL hPR hUH hIH hLE hGT hCRO n hn k hk
  obtain ⟨R, C, β, ε₁, hR, hR1, hC, hβ, hβ1, hε₁, hset⟩ :=
    hSET hPR hUH hIH hLE hGT hLL n hn 1 one_pos le_rfl k hk
  obtain ⟨K₀, c₀, hK₀, hc₀, hproj⟩ := hPROJ n hn
  have hK₀0 : 0 < K₀ := lt_of_lt_of_le one_pos hK₀
  have hC' : 0 ≤ K₀ * (C * (1 + R) ^ 3) := by positivity
  obtain ⟨C₂, hC₂, hode⟩ := hODE hCRO n hn (K₀ * (C * (1 + R) ^ 3)) β hC' hβ hβ1
  have hsum0 : 0 < ∑ i, 1 / (1 + k i) :=
    Finset.sum_pos (fun i _ => by have := hk i; positivity) Finset.univ_nonempty
  obtain ⟨ε₀', c₃, hε₀', hc₃, hs34⟩ := hS34 n hn C₂ β (R * ∑ i, 1 / (1 + k i)) hC₂ hβ
    (mul_pos hR hsum0)
  have hc : 0 < c₀ * c₃ := mul_pos hc₀ hc₃
  refine ⟨5, 20 / (c₀ * c₃), min (min ε₁ (1 / 64)) (min (R ^ 2 * min (1 / 4) ε₀') (R ^ 4)),
    by norm_num, by positivity, by positivity, ?_⟩
  intro ε u hε hεlt hsol v hv hae
  have hεa : ε < ε₁ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε < 1 / 64 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε < R ^ 2 * min (1 / 4) ε₀' :=
    lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hR4 : ε < R ^ 4 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hεc' : ε / R ^ 2 < min (1 / 4) ε₀' := by
    rw [div_lt_iff₀ hR2]
    linarith
  have h4 : ε / R ^ 2 < 1 / 4 := lt_of_lt_of_le hεc' (min_le_left _ _)
  have hε₀'' : ε / R ^ 2 < ε₀' := lt_of_lt_of_le hεc' (min_le_right _ _)
  obtain ⟨V, s, b, hpkg, -, hsn, hfib, hcrit, -⟩ := hset ε hε u hεa hsol v hv hae
  obtain ⟨hb0, hsum⟩ := hcrit rfl
  obtain ⟨σ, hσ, hVσ⟩ := section7_crit_chain hRES hVW n hn k R C β K₀ c₀ C₂ c₃ ε₀' hR hR1 hC hK₀
    hc₀ hc₃ hproj hode hs34 ε hε h4 hε₀'' hR4 V s b hpkg hsn hsum
  obtain ⟨ht, htR⟩ := section7_crit_point n R ε hR h4 σ hσ
  obtain ⟨z, hz, hvz⟩ := hfib (R • σ) htR
  rw [hb0, inner_zero_left, add_zero] at hvz
  have hpath := section7_super_path_lower hPATH hSIGN hLL n hn 1 le_rfl k ε u hε hεb hsol v hv hae
    (R • σ) z ht hz
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpath
  rw [hvz]
  exact section7_crit_final _ ε _ hε hVσ

end PaperFormalization.Internal

end
