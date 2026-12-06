module

public import PaperFormalization.Internal.Section7MainStatementsBranch
public import PaperFormalization.Internal.Section7MainSuperArith
public import PaperFormalization.Internal.Section7MainSuperPath
public import PaperFormalization.Internal.Section7MainSuperChain

/-! # Section7MainSuper

the supercritical assembly of Theorem 1.2 (γ > 1, μ = 1): constants `R, C, β, ε₁` (the setup step), `K₀, c₀` (the first-mode projection), `C₂` (the supercritical radial ODE),
`ε₀′, c₃` (Steps 3–4 (supercritical case) with `m = min(α, β)`, `κ = R`), all before `ε`; for `ε < ε₀` the chain of
`section7_super_chain` gives `σ`, `t = Rσ` with `|t| = 4√ε < R`, the fibre link gives a gap point with
`|v| ≥ (c₀c₃/2) ε^{α/2}`, and the pointwise sign bound and the path estimate give `sup_{Ω_{5√ε}} |∇v| ≥ (c₀c₃/20) ε^{(α−1)/2}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- `t = R • σ` with `|σ| = 4√(ε/R²)` has `|t| = 4√ε`, and `t ∈ ball 0 R` when `ε/R² < 1/16`. -/
theorem section7_super_point (n : ℕ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (h16 : ε / R ^ 2 < 1 / 16) (σ : EuclideanSpace ℝ (Fin (n - 1)))
    (hσ : ‖σ‖ = 4 * Real.sqrt (ε / R ^ 2)) :
    ‖R • σ‖ = 4 * Real.sqrt ε ∧ R • σ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
  have hn : ‖R • σ‖ = 4 * Real.sqrt ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hσ]
    exact section7_super_scale_sqrt R ε 4 hR
  refine ⟨hn, ?_⟩
  rw [mem_ball_zero_iff, hn]
  have hεR : 0 < ε / R ^ 2 := div_pos hε (pow_pos hR 2)
  have h := (section7_super_four_sqrt_mem _ hεR h16).2
  rw [← section7_super_scale_sqrt R ε 4 hR]
  have h' := mul_lt_mul_of_pos_left h hR
  linarith

theorem section7_t7_super_of_nodes : t7_super_of_nodes_statement := by
  intro hSET hRES hPROJ hVW hODE hS34 hPATH hSIGN hLL hPR hUH hIH hLE hGT hRO hROB n hn γ hγ k hk
  have hγ0 : 0 < γ := lt_trans one_pos hγ
  obtain ⟨R, C, β, ε₁, hR, hR1, hC, hβ, hβ1, hε₁, hset⟩ :=
    hSET hPR hUH hIH hLE hGT hLL n hn γ hγ0 hγ.le k hk
  obtain ⟨K₀, c₀, hK₀, hc₀, hproj⟩ := hPROJ n hn
  have hK₀0 : 0 < K₀ := lt_of_lt_of_le one_pos hK₀
  have hα0 : 0 < t7alpha n γ := (section7_super_alpha_bounds n hn γ hγ).1
  have hα1 : t7alpha n γ < 1 := (section7_super_alpha_bounds n hn γ hγ).2
  have hC' : 0 ≤ K₀ * (C * (1 + R) ^ 3) := by positivity
  obtain ⟨C₂, hC₂, hode⟩ := hODE hRO hROB n hn γ hγ (K₀ * (C * (1 + R) ^ 3)) β hC' hβ hβ1
  obtain ⟨ε₀', c₃, hε₀', hc₃, hs34⟩ := hS34 hRO hROB n hn γ hγ C₂ (min (t7alpha n γ) β) (R * 1)
    hC₂ (lt_min hα0 hβ) (by positivity)
  have hc : 0 < c₀ * c₃ := mul_pos hc₀ hc₃
  obtain ⟨ε₂, hε₂, hsmall⟩ := section7_super_small_rpow (c₀ * c₃ / (8 * C))
    ((1 - t7alpha n γ) / 2) (by positivity) (by linarith)
  refine ⟨5, 20 / (c₀ * c₃), min (min ε₁ (1 / 64)) (min (R ^ 2 * min (1 / 16) ε₀') ε₂),
    by norm_num, by positivity, by positivity, ?_⟩
  intro ε u hε hεlt hsol v hv hae
  have hεa : ε < ε₁ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε < 1 / 64 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε < R ^ 2 * min (1 / 16) ε₀' :=
    lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hεc' : ε / R ^ 2 < min (1 / 16) ε₀' := by
    rw [div_lt_iff₀ hR2]
    linarith
  have h16 : ε / R ^ 2 < 1 / 16 := lt_of_lt_of_le hεc' (min_le_left _ _)
  have hε₀'' : ε / R ^ 2 < ε₀' := lt_of_lt_of_le hεc' (min_le_right _ _)
  obtain ⟨V, s, b, hpkg, hb, -, hfib, -, hsup⟩ := hset ε hε u hεa hsol v hv hae
  obtain ⟨hs0, hb1⟩ := hsup hγ
  obtain ⟨σ, hσ, hVσ⟩ := section7_super_chain hRES hVW hRO n hn γ hγ hγ0 R C β K₀ c₀ C₂ c₃ ε₀' hR
    hc₀ hproj hode hs34 ε hε h16 hε₀'' V s b hpkg hs0 hb1
  obtain ⟨ht, htR⟩ := section7_super_point n R ε hR hε h16 σ hσ
  obtain ⟨z, hz, hvz⟩ := hfib (R • σ) htR
  have hbt : |inner ℝ b (R • σ)| ≤ C * (4 * Real.sqrt ε) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ht]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hlow := section7_super_fibre_lower (t7alpha n γ) R C (c₀ * c₃) ε (V (R • σ))
    (inner ℝ b (R • σ)) (v (t7Lift n (R • σ) z)) hα0 hR hR1 hε hc hC (hsmall ε hε hεd)
    (by rw [mul_assoc]; exact hVσ) hbt hvz
  have hpath := section7_super_path_lower hPATH hSIGN hLL n hn γ hγ.le k ε u hε hεb hsol v hv hae
    (R • σ) z ht.le hz
  exact le_trans (ENNReal.ofReal_le_ofReal (section7_super_final _ _ ε _ hε hlow)) hpath

end PaperFormalization.Internal

end
