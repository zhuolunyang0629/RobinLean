module

public import PaperFormalization.Internal.Section7MainDilBScale
public import PaperFormalization.Internal.Section7MainDilBConst

/-! # Section7MainDilBCore

The dilation step of Theorem 1.2, core: from the unit-configuration data at `(με, μγ)` (a C¹ representative `v′`
with the two lower bounds on `narrow₁(με, c′√(με))`) and the dilation identity `u′(μx) = μ u(x)`, the
representative `v = μ⁻¹ v′(μ ·)` of `u` satisfies the conclusion of Theorem 1.2 with `c = c′/√μ` and
`C = C′·max(1 + |log μ|/log 4, μ^{−(α−1)/2})`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section7_dilB_supNorm_le (n : ℕ) (hn : 2 ≤ n) (μ ε c' : ℝ) (hμ : 0 < μ)
    (v' : EuclideanSpace ℝ (Fin n) → ℝ) (hv' : ContDiffOn ℝ 1 v' (t7U n hn (μ * ε))) :
    section3SupNorm (t7narrow n hn (μ * ε) (c' * Real.sqrt (μ * ε))) (fderiv ℝ v') ≤
      section3SupNorm (t7DilNarrow n hn μ ε (c' / Real.sqrt μ * Real.sqrt ε))
        (fderiv ℝ (fun x => μ⁻¹ * v' (μ • x))) := by
  unfold section3SupNorm
  refine iSup_le fun y => ?_
  have hyx : μ • (μ⁻¹ • (y : EuclideanSpace ℝ (Fin n))) = y := smul_inv_smul₀ hμ.ne' _
  have hy : μ • (μ⁻¹ • (y : EuclideanSpace ℝ (Fin n))) ∈
      t7narrow n hn (μ * ε) (μ * (c' / Real.sqrt μ * Real.sqrt ε)) := by
    rw [hyx, section7_dilB_radius μ ε c' hμ]; exact y.2
  have hx := section7_dilB_mem_narrow n hn μ ε _ hμ _ hy
  have hyU : (y : EuclideanSpace ℝ (Fin n)) ∈ t7U n hn (μ * ε) := y.2.1
  have hd : DifferentiableAt ℝ v' (μ • (μ⁻¹ • (y : EuclideanSpace ℝ (Fin n)))) := by
    rw [hyx]
    exact (hv'.differentiableOn one_ne_zero _ hyU).differentiableAt
      ((section7_dilB_isOpen_U1 n hn _).mem_nhds hyU)
  refine le_iSup_of_le (⟨μ⁻¹ • (y : EuclideanSpace ℝ (Fin n)), hx⟩ :
    t7DilNarrow n hn μ ε (c' / Real.sqrt μ * Real.sqrt ε)) (le_of_eq ?_)
  rw [section7_dilB_fderiv hμ v' _ hd, hyx]

theorem section7_dilB_core (n : ℕ) (hn : 2 ≤ n) (μ γ ε c' C' : ℝ) (hμ : 0 < μ) (hε : 0 < ε)
    (hε4 : μ * ε < 1 / 4) (hC' : 0 < C') (w w' v' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hscale : ∀ᵐ x ∂volume.restrict (t7DilU n hn μ ε), w' (μ • x) = μ * w x)
    (hv'C : ContDiffOn ℝ 1 v' (t7U n hn (μ * ε)))
    (hv'ae : v' =ᵐ[volume.restrict (t7U n hn (μ * ε))] w')
    (hcrit : μ * γ = 1 → ENNReal.ofReal (1 / C' * |Real.log (μ * ε)|) ≤
      section3SupNorm (t7narrow n hn (μ * ε) (c' * Real.sqrt (μ * ε))) (fderiv ℝ v'))
    (hsuper : 1 < μ * γ → ENNReal.ofReal (1 / C' * (μ * ε) ^ ((t7alpha n (μ * γ) - 1) / 2)) ≤
      section3SupNorm (t7narrow n hn (μ * ε) (c' * Real.sqrt (μ * ε))) (fderiv ℝ v')) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7DilU n hn μ ε) ∧
      v =ᵐ[volume.restrict (t7DilU n hn μ ε)] w ∧
      (γ = 1 / μ → ENNReal.ofReal (1 / (C' * max (1 + |Real.log μ| / Real.log 4)
          (μ ^ (-((t7alpha n (μ * γ) - 1) / 2)))) * |Real.log ε|) ≤
        section3SupNorm (t7DilNarrow n hn μ ε (c' / Real.sqrt μ * Real.sqrt ε)) (fderiv ℝ v)) ∧
      (1 / μ < γ → ENNReal.ofReal (1 / (C' * max (1 + |Real.log μ| / Real.log 4)
          (μ ^ (-((t7alpha n (μ * γ) - 1) / 2)))) * ε ^ ((t7alpha n (μ * γ) - 1) / 2)) ≤
        section3SupNorm (t7DilNarrow n hn μ ε (c' / Real.sqrt μ * Real.sqrt ε)) (fderiv ℝ v)) := by
  have hsup := section7_dilB_supNorm_le n hn μ ε c' hμ v' hv'C
  refine ⟨fun x => μ⁻¹ * v' (μ • x), section7_dilB_contDiffOn n hn μ ε hμ v' hv'C,
    section7_dilB_ae n hn μ ε hμ w w' v' hscale hv'ae, fun hγ1 => ?_, fun hγ1 => ?_⟩
  · have h1 : μ * γ = 1 := by rw [hγ1, mul_one_div_cancel hμ.ne']
    exact le_trans (ENNReal.ofReal_le_ofReal (section7_dilB_crit_const μ ε C' hμ hε hε4 hC' _
      (le_max_left _ _))) (le_trans (hcrit h1) hsup)
  · have h1 : 1 < μ * γ := by rw [div_lt_iff₀ hμ] at hγ1; linarith
    exact le_trans (ENNReal.ofReal_le_ofReal (section7_dilB_super_const μ ε C' _ hμ hε hC' _
      (le_max_right _ _))) (le_trans (hsuper h1) hsup)

end PaperFormalization.Internal

end
