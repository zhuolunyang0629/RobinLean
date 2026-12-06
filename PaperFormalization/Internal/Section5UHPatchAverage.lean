module

public import PaperFormalization.Frozen.Section3AverageL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Section 5 (Lemma 5.5): averaged L² lower bound

If `|f| ≥ D` on `N ⊆ N₂`, `0 < vol N`, `vol N₂ < ∞` and `vol N₂ ≤ Λ vol N` with `Λ ≥ 1`, then the
normalized L² norm of `f` on `N₂` is at least `D / Λ` (we only need `D ≤ Λ · m` from `≤ m`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section5_uh_avg_lower {n : ℕ} {N N₂ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {D m Λ : ℝ}
    (hN : MeasurableSet N) (hNN₂ : N ⊆ N₂) (hpos : 0 < volume N) (hfin : volume N₂ < ∞)
    (hΛ : 1 ≤ Λ) (hvol : volume N₂ ≤ ENNReal.ofReal Λ * volume N) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hf : ∀ x ∈ N, D ≤ |f x|) (havg : section3AverageL2 N₂ f ≤ ENNReal.ofReal m) :
    D ≤ Λ * m := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hNfin : volume N < ∞ := (measure_mono hNN₂).trans_lt hfin
  have hN₂pos : 0 < volume N₂ := hpos.trans_le (measure_mono hNN₂)
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (volume N₂)⁻¹ • volume.restrict N
  have hνle : ν ≤ (volume N₂)⁻¹ • volume.restrict N₂ := by
    refine Measure.le_iff'.2 fun s => ?_
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff'.1 (Measure.restrict_mono hNN₂ le_rfl) s) _
  have hνuniv : ν Set.univ = (volume N₂)⁻¹ * volume N := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hlowν : (ENNReal.ofReal Λ)⁻¹ ≤ ν Set.univ := by
    rw [hνuniv]
    have hΛne : ENNReal.ofReal Λ ≠ 0 := by simpa using hΛ0
    calc (ENNReal.ofReal Λ)⁻¹ = (ENNReal.ofReal Λ)⁻¹ * ((volume N)⁻¹ * volume N) := by
          rw [ENNReal.inv_mul_cancel hpos.ne' hNfin.ne, mul_one]
      _ = (ENNReal.ofReal Λ * volume N)⁻¹ * volume N := by
          rw [ENNReal.mul_inv (Or.inl hΛne) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
      _ ≤ (volume N₂)⁻¹ * volume N := mul_le_mul_left (ENNReal.inv_le_inv.2 hvol) _
  have hν0 : ν ≠ 0 := by
    intro h0
    have : ν Set.univ = 0 := by simp [h0]
    rw [this] at hlowν
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (le_antisymm hlowν bot_le)
  have hmono : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => D) 2 ν ≤ eLpNorm f 2 ν := by
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    refine Measure.ae_smul_measure (ae_restrict_of_forall_mem hN fun x hx => ?_) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD]
    exact hf x hx
  have hchain : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => D) 2 ν ≤ ENNReal.ofReal m :=
    hmono.trans ((eLpNorm_mono_measure f hνle).trans havg)
  rw [eLpNorm_const D two_ne_zero hν0, Real.enorm_of_nonneg hD] at hchain
  have he : (1 / ENNReal.toReal 2 : ℝ) = 1 / 2 := by norm_num
  rw [he] at hchain
  have hinvle : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
  have hinv0 : 0 < Λ⁻¹ := inv_pos.2 hΛ0
  have hz : Λ⁻¹ ≤ Λ⁻¹ ^ ((1 : ℝ) / 2) := by
    calc Λ⁻¹ = Λ⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Λ⁻¹ ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hinv0 hinvle (by norm_num)
  have hlow : ENNReal.ofReal (D * Λ⁻¹ ^ ((1 : ℝ) / 2)) ≤ ENNReal.ofReal m := by
    calc ENNReal.ofReal (D * Λ⁻¹ ^ ((1 : ℝ) / 2))
        = ENNReal.ofReal D * (ENNReal.ofReal Λ)⁻¹ ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.ofReal_mul hD, ← ENNReal.ofReal_inv_of_pos hΛ0,
            ENNReal.ofReal_rpow_of_nonneg hinv0.le (by norm_num)]
      _ ≤ ENNReal.ofReal D * ν Set.univ ^ ((1 : ℝ) / 2) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hlowν (by norm_num)) _
      _ ≤ ENNReal.ofReal m := hchain
  have hreal := (ENNReal.ofReal_le_ofReal_iff hm).1 hlow
  have h1 : D * Λ⁻¹ ≤ m := le_trans (mul_le_mul_of_nonneg_left hz hD) hreal
  calc D = (D * Λ⁻¹) * Λ := by field_simp
    _ ≤ m * Λ := mul_le_mul_of_nonneg_right h1 hΛ0.le
    _ = Λ * m := mul_comm _ _

end PaperFormalization.Internal
