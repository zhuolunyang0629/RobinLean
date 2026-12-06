module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

set_option autoImplicit false

@[expose] public section

open scoped ContDiff Topology
open Filter

namespace PaperFormalization.Internal

abbrev Section4FlatteningE (d : ℕ) := EuclideanSpace ℝ (Fin d)

def section4FlatteningPair {d : ℕ} (h₀ h₁ : Section4FlatteningE d → ℝ) :
    Fin 2 → Section4FlatteningE d → ℝ :=
  fun i => if i = 0 then h₀ else h₁

theorem section4Flattening_ratio_bounds {δ A : ℝ} (hδ : 0 < δ)
    (hA : 0 < A) (hAδ : A < δ) : 0 < A / δ ∧ A / δ < 1 := by
  constructor
  · exact div_pos hA hδ
  · exact (div_lt_iff₀ hδ).2 (by nlinarith [hAδ])

@[simp] theorem section4FlatteningPair_zero {d : ℕ} (h₀ h₁ : Section4FlatteningE d → ℝ) :
    section4FlatteningPair h₀ h₁ 0 = h₀ := by
  simp [section4FlatteningPair]

@[simp] theorem section4FlatteningPair_one {d : ℕ} (h₀ h₁ : Section4FlatteningE d → ℝ) :
    section4FlatteningPair h₀ h₁ 1 = h₁ := by
  simp [section4FlatteningPair]

def section4FlatteningDelta {d : ℕ} (ε : ℝ) (h₀ h₁ : Section4FlatteningE d → ℝ)
    (t : Section4FlatteningE d) : ℝ :=
  ε + h₀ t - h₁ t

def section4FlatteningY {n : ℕ} (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
    WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ) : Set (Section4FlatteningE n) :=
  {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}

def section4FlatteningW {n : ℕ} (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ε R : ℝ) (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ) : Set (Section4FlatteningE n) :=
  PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
    (section4FlatteningPair h₀ h₁) 0 R

theorem section4FlatteningDelta_lower_bound {d : ℕ} {R ε c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (h₀ h₁ : Section4FlatteningE d → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁)) {t : Section4FlatteningE d}
    (ht : t ∈ Metric.ball 0 R) :
    ε ≤ section4FlatteningDelta ε h₀ h₁ t ∧ 0 < section4FlatteningDelta ε h₀ h₁ t := by
  have hgap : c₁ * ‖t‖ ^ 2 ≤ h₀ t - h₁ t := by
    simpa only [section4FlatteningPair_zero, section4FlatteningPair_one] using hgeom.2.1 t ht
  have hn : 0 ≤ ‖t‖ ^ 2 := sq_nonneg ‖t‖
  have hprod : 0 ≤ c₁ * ‖t‖ ^ 2 := mul_nonneg hc₁.le hn
  constructor <;> unfold section4FlatteningDelta <;> linarith

theorem section4FlatteningY_isOpen {n : ℕ} (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
    WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) {ε R : ℝ} :
    IsOpen (section4FlatteningY Q ε R) := by
  have hnorm : Continuous fun y : Section4FlatteningE n => ‖(Q y).fst‖ := by fun_prop
  have hsnd : Continuous fun y : Section4FlatteningE n => |(Q y).snd| := by fun_prop
  change IsOpen ({y | ‖(Q y).fst‖ < R} ∩ {y | |(Q y).snd| < ε})
  exact (isOpen_lt hnorm continuous_const).inter (isOpen_lt hsnd continuous_const)

end PaperFormalization.Internal

end
