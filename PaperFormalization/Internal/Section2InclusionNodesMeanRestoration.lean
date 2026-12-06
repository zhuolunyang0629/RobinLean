module

public import PaperFormalization.Internal.Section2NormMean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Restrict

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_mean_restoration : ∀ (n : ℕ) (β : ℝ≥0) (W : 𝒪 n)
  (u v : 𝔼 n → ℝ) (c : ℝ),
  ContinuousOn v (closure (W : Set (𝔼 n))) →
  v =ᵐ[volume.restrict (W : Set (𝔼 n))] (fun x => u x - c) →
  ContinuousOn (fun x => v x + c) (closure (W : Set (𝔼 n))) ∧
  (fun x => v x + c) =ᵐ[volume.restrict (W : Set (𝔼 n))] u ∧
  Section3.section3HolderSeminorm β (closure (W : Set (𝔼 n))) (fun x => v x + c) =
    Section3.section3HolderSeminorm β (closure (W : Set (𝔼 n))) v := by
  intro n β W u v c hv hEq
  refine ⟨hv.add continuousOn_const, ?_, ?_⟩
  · filter_upwards [hEq] with x hx
    linarith
  · exact section2_holder_mean_invariance n β (closure (W : Set (𝔼 n))) v c

theorem section2_uniform_constant : ∀ (A : Fin 2 → ℝ), (∀ i, 0 < A i) →
  ∀ (γ₀ : ℝ), 0 < γ₀ →
  let C : ℝ := 2 * max (A 0) (A 1) / γ₀
  0 < C ∧ ∀ (γ : ℝ), γ₀ ≤ γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
    ∀ (F : ℝ≥0∞) (i : Fin 2),
    ENNReal.ofReal (A i) * (ENNReal.ofReal (2 / (k i * γ)) * F) ≤
      ENNReal.ofReal (C / k i) * F := by
  intro A hA γ₀ hγ₀
  dsimp
  let M : ℝ := max (A 0) (A 1)
  have hM : 0 < M := lt_of_lt_of_le (hA 0) (le_max_left _ _)
  have hmax : 0 < max (A 0) (A 1) := by simpa [M] using hM
  refine ⟨div_pos (mul_pos (by norm_num) hmax) hγ₀, ?_⟩
  intro γ hγ k hk F i
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hAiPos : 0 ≤ A i := le_of_lt (hA i)
  have hAi : A i ≤ M := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcoef : A i * (2 / (k i * γ)) ≤ (2 * M / γ₀) / k i := by
    have hkpos := hk i
    have hden₀ : 0 < k i * γ₀ := mul_pos hkpos hγ₀
    have hden : 0 < k i * γ := mul_pos hkpos hγpos
    have hdenCmp : k i * γ₀ ≤ k i * γ :=
      mul_le_mul_of_nonneg_left hγ (le_of_lt hkpos)
    calc
      A i * (2 / (k i * γ)) ≤ M * (2 / (k i * γ)) :=
        mul_le_mul_of_nonneg_right hAi (by positivity)
      _ ≤ M * (2 / (k i * γ₀)) := by
        apply mul_le_mul_of_nonneg_left
        · exact (div_le_div_iff₀ hden hden₀).2 (by nlinarith [hdenCmp])
        · exact le_of_lt hM
      _ = (2 * M / γ₀) / k i := by field_simp
  have hcoefENN : ENNReal.ofReal (A i * (2 / (k i * γ))) ≤
      ENNReal.ofReal ((2 * M / γ₀) / k i) := ENNReal.ofReal_le_ofReal hcoef
  calc
    ENNReal.ofReal (A i) * (ENNReal.ofReal (2 / (k i * γ)) * F) =
        ENNReal.ofReal (A i * (2 / (k i * γ))) * F := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hAiPos]
    _ ≤ ENNReal.ofReal ((2 * max (A 0) (A 1) / γ₀) / k i) * F := by
          gcongr

end PaperFormalization.Internal

end
