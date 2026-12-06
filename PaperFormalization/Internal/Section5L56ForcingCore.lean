module

public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Lemma 5.6: helper lemmas for the forcing package

Pieces of the forcing package `section5_l56_forcing_package_of` Lemma 5.6:
the choice of `G̃₂` (critical vs. non-critical branch), the congruence of the reduced-solution predicate in
its forcing, and the pointwise (a.e. on the ball) transfer of the Section 4 fibre identities and bounds with
constant `C₄`, together with the forcing bounds of `section5_affine_forcing_bounds` with constant `C₆`, to the Lemma 5.6 tail with
any constant `C ≥ C₄ + C₆` (using the ENNReal absorption lemma and `0 < k i`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The modified forcing `G̃₂`: `Gcrit` in the critical branch `μ γ = 1`, `G₂` otherwise. -/
theorem section5_l56_tilde_exists {d : ℕ} (R₀ μ γ : ℝ)
    (G₂ Gcrit : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG₂ : LocallyIntegrableOn G₂ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) volume)
    (hGc : ContinuousOn Gcrit (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)) :
    ∃ Gt₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      LocallyIntegrableOn Gt₂ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) volume ∧
      ∀ t, (μ * γ ≠ 1 → Gt₂ t = G₂ t) ∧ (μ * γ = 1 → Gt₂ t = Gcrit t) := by
  by_cases hcrit : μ * γ = 1
  · exact ⟨Gcrit, hGc.locallyIntegrableOn measurableSet_ball,
      fun _ => ⟨fun h => absurd hcrit h, fun _ => rfl⟩⟩
  · exact ⟨G₂, hG₂, fun _ => ⟨fun _ => rfl, fun h => absurd h hcrit⟩⟩

/-- The reduced-solution predicate depends on the forcing only pointwise. -/
theorem section5_l56_reduced_congr {d : ℕ} (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (u : ↥(Sobolev.h1_subspace B))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G G' : EuclideanSpace ℝ (Fin d) → ℝ) (hGG : ∀ t, G' t = G t)
    (h : Section5.section5_is_reduced_solution B ε μ γ hε hμ hγ u F G) :
    Section5.section5_is_reduced_solution B ε μ γ hε hμ hγ u F G' := by
  have hfun : G' = G := funext hGG
  rw [hfun]
  exact h

/-- The a.e. part of the forcing package: transfer of the Section 4 fibre block (constant `C₄`, functions `b`, `Db`) and the
pointwise forcing bounds (constant `C₆`) to the Lemma 5.6 tail (constant `C`, functions `vb =ᵐ b`,
`vD =ᵐ Db`, the split `G̃₁ = G₁ + G₂ − G̃₂`). -/
theorem section5_l56_forcing_ae_core {d : ℕ} (ε R₀ γ μ C C₄ C₆ : ℝ) (β : ℝ≥0) (k : Fin 2 → ℝ)
    (hε : 0 < ε) (hC₄ : 0 ≤ C₄) (hC₆ : 0 ≤ C₆) (hk : ∀ i, 0 < k i) (hC : C₄ + C₆ ≤ C)
    (hL7 : section5_l56_tilde_forcing_arith_statement)
    (v dd : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p c : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) → ℝ) (s tr g gNew : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ) (Db F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G₁ G₂ Gt₁ Gt₂ vb : EuclideanSpace ℝ (Fin d) → ℝ)
    (vD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hblock : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀),
      IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => |dd t z|) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => dd t z • c t z) (Set.Ioo (-ε) ε) ∧
      b t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
      Db t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
      F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, dd t z • c t z)) - e t • Db t ∧
      G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) ∧
      G₂ t = -γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t ∧
      ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C₄ *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dd t z|)) +
         ENNReal.ofReal |e t| * ENNReal.ofReal ‖Db t‖) ∧
      ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C₄ *
        (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
         ENNReal.ofReal (‖t‖ ^ 2 * |b t|)))
    (hvb : vb =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)] b)
    (hvD : vD =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)] Db)
    (hforce : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      (μ * γ ≠ 1 → |-γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t| ≤
        C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * γ = 1 → |-γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)| ≤ C₆ * (1 / k 0 + 1 / k 1) * ‖t‖ ∧
        |(-γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t) -
          -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)| ≤ C₆ * ‖t‖ ^ 2))
    (hGt₂ : ∀ t, (μ * γ ≠ 1 → Gt₂ t = G₂ t) ∧
      (μ * γ = 1 → Gt₂ t = -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)))
    (hGt₁ : ∀ t, Gt₁ t = G₁ t + G₂ t - Gt₂ t) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀),
      IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => |dd t z|) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => dd t z • c t z) (Set.Ioo (-ε) ε) ∧
      vb t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
      vD t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
      F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, dd t z • c t z)) - e t • vD t ∧
      G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * vb t) ∧
      G₂ t = -γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t ∧
      (μ * γ ≠ 1 → Gt₂ t = G₂ t) ∧
      (μ * γ = 1 → Gt₂ t = -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)) ∧
      Gt₁ t = G₁ t + G₂ t - Gt₂ t ∧
      ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dd t z|)) +
          ENNReal.ofReal |e t| * ENNReal.ofReal ‖vD t‖) ∧
      ENNReal.ofReal |Gt₁ t| ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |vb t|) + ENNReal.ofReal (‖t‖ ^ 2)) ∧
      (μ * γ ≠ 1 → |Gt₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * γ = 1 → |Gt₂ t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖) := by
  have hball : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀),
      t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := ae_restrict_mem measurableSet_ball
  have hC4C : C₄ ≤ C := by linarith
  have hC6C : C₆ ≤ C := by linarith
  filter_upwards [hblock, hvb, hvD, hball] with t ht hvbt hvDt htb
  obtain ⟨i1, i2, i3, i4, eb, eDb, eF, eG1, eG2, bF, bG1⟩ := ht
  have hf := hforce t htb
  have htn : 0 ≤ ‖t‖ := norm_nonneg t
  have hX : |G₂ t - Gt₂ t| ≤ C₆ * ‖t‖ ^ 2 := by
    by_cases hcrit : μ * γ = 1
    · rw [(hGt₂ t).2 hcrit, eG2]
      exact (hf.2 hcrit).2
    · rw [(hGt₂ t).1 hcrit, sub_self, abs_zero]
      exact mul_nonneg hC₆ (sq_nonneg _)
  have hG1' : ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C₄ *
      (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
        ENNReal.ofReal (‖t‖ ^ 2 * |vb t|)) := by
    rw [hvbt]
    exact bG1
  have hGt1 : ENNReal.ofReal |Gt₁ t| ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
        ENNReal.ofReal (‖t‖ ^ 2 * |vb t|) + ENNReal.ofReal (‖t‖ ^ 2)) := by
    have hA := hL7 C₄ C₆ C ε (vb t) (G₁ t) (G₂ t - Gt₂ t) ‖t‖
      (eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε))) hC₄ hC₆ hε.le htn hC hG1' hX
    have hsplit : Gt₁ t = G₁ t + (G₂ t - Gt₂ t) := by
      rw [hGt₁ t]
      ring
    rw [hsplit]
    exact hA
  have hFb : ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dd t z|)) +
        ENNReal.ofReal |e t| * ENNReal.ofReal ‖vD t‖) := by
    rw [hvDt]
    exact bF.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC4C) zero_le)
  have hnc : μ * γ ≠ 1 → |Gt₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ)) := by
    intro hcrit
    rw [(hGt₂ t).1 hcrit, eG2]
    exact (hf.1 hcrit).trans (mul_le_mul_of_nonneg_right hC6C (Real.rpow_nonneg htn _))
  have hcr : μ * γ = 1 → |Gt₂ t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖ := by
    intro hcrit
    rw [(hGt₂ t).2 hcrit]
    have hs : 0 ≤ (1 / k 0 + 1 / k 1) * ‖t‖ :=
      mul_nonneg (add_nonneg (one_div_pos.mpr (hk 0)).le (one_div_pos.mpr (hk 1)).le) htn
    calc |-γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)| ≤ C₆ * (1 / k 0 + 1 / k 1) * ‖t‖ :=
          (hf.2 hcrit).1
      _ = C₆ * ((1 / k 0 + 1 / k 1) * ‖t‖) := by ring
      _ ≤ C * ((1 / k 0 + 1 / k 1) * ‖t‖) := mul_le_mul_of_nonneg_right hC6C hs
      _ = C * (1 / k 0 + 1 / k 1) * ‖t‖ := by ring
  have eb' : vb t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) := by rw [hvbt]; exact eb
  have eDb' : vD t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) := by rw [hvDt]; exact eDb
  have eF' : F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, dd t z • c t z)) - e t • vD t := by
    rw [hvDt]; exact eF
  have eG1' : G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * vb t) := by
    rw [hvbt]; exact eG1
  exact ⟨i1, i2, i3, i4, eb', eDb', eF', eG1', eG2, (hGt₂ t).1, (hGt₂ t).2, hGt₁ t, hFb, hGt1,
    hnc, hcr⟩

end PaperFormalization.Internal

end
