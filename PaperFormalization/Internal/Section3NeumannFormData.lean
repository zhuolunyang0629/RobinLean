module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: real bounds from the frozen sup/Hölder seminorms, the ENNReal
packaging of data bounds, continuity from Lipschitz/Hölder bounds. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFData

open PaperFormalization.Section3

theorem section3NF_supNorm_toReal {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : section3SupNorm S f ≠ ⊤) :
    ∀ x ∈ S, |f x| ≤ (section3SupNorm S f).toReal := by
  intro x hx
  have h := (section3SupNorm_le_iff S f (section3SupNorm S f).toReal ENNReal.toReal_nonneg).1
    (by rw [ENNReal.ofReal_toReal hf]) x hx
  simpa [Real.norm_eq_abs] using h

theorem section3NF_holder_toReal {d : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : section3HolderSeminorm β S f ≠ ⊤) :
    ∀ x ∈ S, ∀ y ∈ S,
      |f x - f y| ≤ (section3HolderSeminorm β S f).toReal * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have h := (section3HolderSeminorm_le_iff_holderWith β S f
    (section3HolderSeminorm β S f).toReal ENNReal.toReal_nonneg).1
    (by rw [ENNReal.ofReal_toReal hf])
  have := h.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm] at this
  exact this

theorem section3NF_continuousOn_of_holderNorm {d : ℕ} (β : ℝ≥0) (hβ : 0 < β)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : section3HolderNorm β S f < (⊤ : ℝ≥0∞)) : ContinuousOn f S := by
  have hs := ((section3HolderNorm_lt_top_iff β S f).1 hf).2.ne
  have h := (section3HolderSeminorm_le_iff_holderWith β S f
    (section3HolderSeminorm β S f).toReal ENNReal.toReal_nonneg).1
    (by rw [ENNReal.ofReal_toReal hs])
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.continuous hβ

theorem section3NF_ennreal_bound {a b : Fin 2 → ℝ≥0∞} {K x : ℝ} (hK : 0 < K)
    (h : (∀ i, a i ≠ ⊤ ∧ b i ≠ ⊤) →
      x ≤ K * ((a 0).toReal + (b 0).toReal + ((a 1).toReal + (b 1).toReal))) :
    ENNReal.ofReal x ≤ ENNReal.ofReal K * ∑ i : Fin 2, (a i + b i) := by
  rw [Fin.sum_univ_two]
  by_cases hD : a 0 + b 0 + (a 1 + b 1) = ⊤
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  · simp only [ENNReal.add_eq_top, not_or] at hD
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hD
    have hall : ∀ i, a i ≠ ⊤ ∧ b i ≠ ⊤ := by
      intro i; fin_cases i
      · exact ⟨h1, h2⟩
      · exact ⟨h3, h4⟩
    calc ENNReal.ofReal x ≤ ENNReal.ofReal (K * ((a 0).toReal + (b 0).toReal +
          ((a 1).toReal + (b 1).toReal))) := ENNReal.ofReal_le_ofReal (h hall)
      _ = ENNReal.ofReal K * (a 0 + b 0 + (a 1 + b 1)) := by
          rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2, ENNReal.ofReal_toReal h3,
            ENNReal.ofReal_toReal h4]

theorem section3NF_continuousOn_of_lip {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S : Set E} {f : E → F} {K : ℝ}
    (h : ∀ z ∈ S, ∀ y ∈ S, ‖f z - f y‖ ≤ K * ‖z - y‖) : ContinuousOn f S :=
  (LipschitzOnWith.of_dist_le' (K := K) fun x hx y hy => by
    simpa [dist_eq_norm] using h x hx y hy).continuousOn

end NFData

end PaperFormalization.Internal
