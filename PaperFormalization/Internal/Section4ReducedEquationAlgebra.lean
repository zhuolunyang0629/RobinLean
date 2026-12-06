module

public import PaperFormalization.Internal.Section4FlatteningDerivative
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 4: algebra

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_adjoint_pair {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (y q : Section4FlatteningE n) (w : Section4FlatteningE (n - 1)) (s : ℝ) :
    inner ℝ (Q ((ContinuousLinearMap.adjoint
      (section4FlatteningMapDerivative ε h₀ h₁ Q y)) q)) (WithLp.toLp 2 (w,s)) =
      inner ℝ (Q q).fst w + (Q q).snd *
        (fderiv ℝ h₁ (Q y).fst w +
          (section4FlatteningDelta ε h₀ h₁ (Q y).fst * ((2 * ε)⁻¹ * s) +
          ((Q y).snd + ε) / (2 * ε) *
            (fderiv ℝ h₀ (Q y).fst w - fderiv ℝ h₁ (Q y).fst w))) := by
  rw [← Q.apply_symm_apply (WithLp.toLp 2 (w,s)), Q.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left, ← Q.inner_map_map]
  simp [section4FlatteningMapDerivative, WithLp.prod_inner_apply]
  ring

theorem section4Reduced_adjoint_flux {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (y q : Section4FlatteningE n) :
    let D := ContinuousLinearMap.adjoint (section4FlatteningMapDerivative ε h₀ h₁ Q y) q
    let c := (-2 * ε) • gradient h₁ (Q y).fst -
      ((Q y).snd + ε) • (gradient h₀ (Q y).fst - gradient h₁ (Q y).fst)
    section4FlatteningDelta ε h₀ h₁ (Q y).fst • (Q D).fst + (Q D).snd • c =
      section4FlatteningDelta ε h₀ h₁ (Q y).fst • (Q q).fst := by
  dsimp only
  let D := ContinuousLinearMap.adjoint (section4FlatteningMapDerivative ε h₀ h₁ Q y) q
  have hd : (Q D).snd =
      section4FlatteningDelta ε h₀ h₁ (Q y).fst * (2 * ε)⁻¹ * (Q q).snd := by
    have hh := section4Reduced_adjoint_pair ε h₀ h₁ Q y q 0 1
    simpa [D, mul_comm] using hh
  have hp (w : Section4FlatteningE (n - 1)) :
      inner ℝ (Q D).fst w = inner ℝ (Q q).fst w + (Q q).snd *
        (fderiv ℝ h₁ (Q y).fst w + ((Q y).snd + ε) / (2 * ε) *
          (fderiv ℝ h₀ (Q y).fst w - fderiv ℝ h₁ (Q y).fst w)) := by
    have hh := section4Reduced_adjoint_pair ε h₀ h₁ Q y q w 0
    simpa [D] using hh
  change section4FlatteningDelta ε h₀ h₁ (Q y).fst • (Q D).fst + (Q D).snd • _ = _
  apply ext_inner_right ℝ
  intro w
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left, inner_gradient_left]
  rw [hp, hd]
  field_simp [ne_of_gt hε]
  ring

theorem section4Reduced_forcing_flux {d : ℕ} (ε μ h₀ h₁ : ℝ)
    (t Db J : EuclideanSpace ℝ (Fin d)) :
    (ε + μ * ‖t‖ ^ 2) • Db -
      (-((2 * ε)⁻¹ • J) - (h₀ - h₁ - μ * ‖t‖ ^ 2) • Db) =
      (ε + h₀ - h₁) • Db + (2 * ε)⁻¹ • J := by
  module

end PaperFormalization.Internal

end
