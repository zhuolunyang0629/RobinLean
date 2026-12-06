module

public import PaperFormalization.Internal.Section8NFCoeff
public import PaperFormalization.Internal.Section3NeumannFormFacesFibre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Section 8, the Neumann form identity, the variable slab density on a vertical fibre

`s8NFFaceDensity` (Neumann form minus principal part) for the coefficients of `Section8NFCoeff`; its fibre
form is the Section 5 `section3NFFaceDensity_fibre` with `ŝᵢ ↦ ŝᵢ/Γ̂ᵢ`, `γ ↦ 1` (here `Γ̂ᵢ` depends on `z'` only). The per-fibre identity then follows from
the generic `section3NF_fibre_ibp` at `γ := 1`, with the face terms of the weighted data `Γ⁻¹g`, `Γ⁻¹τ`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Face data weighted by the inverse bonding: `(Γ⁻¹ f)ᵢ(t) = Γᵢ(t)⁻¹ fᵢ(t)`. -/
noncomputable def s8NFWeighted {d : ℕ} (Γ f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun i t => (Γ i t)⁻¹ * f i t

/-- The variable slab density: Neumann form minus principal part, before integration. -/
noncomputable def s8NFFaceDensity (Γ h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (ζ w : Section4FlatteningE n → ℝ)
    (Dw : Section4FlatteningE n → Section4FlatteningE n) (z : Section4FlatteningE n) : ℝ :=
  (fderiv ℝ ζ z) (w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z) -
    (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) + s8NFZeroth Γ h Q ξ r z * w z -
      s8NFSource Γ h g Q ξ r z) * ζ z

/-- On a vertical fibre the variable density is `r (Φ' w + Φ ∂ₙw − Θ')` with the areas `ŝᵢ/Γ̂ᵢ`. -/
theorem s8NFFaceDensity_fibre {r : ℝ} (hr : r ≠ 0)
    (Γ h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (ζ w : Section4FlatteningE n → ℝ)
    (Dw : Section4FlatteningE n → Section4FlatteningE n) (z' : Section4FlatteningE (n - 1))
    (s : ℝ) :
    s8NFFaceDensity Γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s))) =
      r * 1⁻¹ *
      (((((Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) / Γ 0 (ξ + r • z')) +
            (Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) / Γ 1 (ξ + r • z'))) / (2 * r)) *
            ζ (Q.symm (WithLp.toLp 2 (z', s))) +
          (((s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) / Γ 0 (ξ + r • z')) -
            (1 - (s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) / Γ 1 (ξ + r • z'))) *
            (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q)) *
          w (Q.symm (WithLp.toLp 2 (z', s))) +
        (((s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) / Γ 0 (ξ + r • z')) -
            (1 - (s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) / Γ 1 (ξ + r • z'))) *
          ζ (Q.symm (WithLp.toLp 2 (z', s))) * (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd -
        ((((Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) / Γ 0 (ξ + r • z')) * g 0 (ξ + r • z') +
            (Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) / Γ 1 (ξ + r • z')) * g 1 (ξ + r • z')) / (2 * r)) *
            ζ (Q.symm (WithLp.toLp 2 (z', s))) +
          (((s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) / Γ 0 (ξ + r • z')) *
              g 0 (ξ + r • z') -
            (1 - (s + r) / (2 * r)) * (Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) / Γ 1 (ξ + r • z')) *
              g 1 (ξ + r • z')) *
            (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q))) := by
  simp only [s8NFFaceDensity, s8NFDrift, s8NFFlux, s8NFZeroth,
    s8NFSource, s8NFArea, s8NFBond, section3NFArea, section3NFData, section3LocalChartLam,
    section3LocalChartPoint, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, map_sub, map_smul, smul_eq_mul, inner_neg_left, real_inner_smul_left,
    section3NF_inner_vert']
  field_simp
  ring

/-- Per-fibre identity: the vertical integral of the variable slab density is `r Σᵢ` face terms of the
weighted data `Γ⁻¹g`, `Γ⁻¹τ`. -/
theorem s8NF_fibre_identity {r : ℝ} (hr : 0 < r)
    (Γ h g τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) {ζ : Section4FlatteningE n → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (w : Section4FlatteningE n → ℝ) (Dw : Section4FlatteningE n → Section4FlatteningE n)
    (z' : Section4FlatteningE (n - 1)) (W : ℝ → ℝ)
    (hWae : W =ᵐ[volume.restrict (Ioo (-r) r)] fun s => w (Q.symm (WithLp.toLp 2 (z', s))))
    (hWc : ContinuousOn W (Icc (-r) r))
    (hWftc : ∀ z₁ ∈ Icc (-r) r, ∀ z₂ ∈ Icc (-r) r,
      W z₂ - W z₁ = ∫ s in z₁..z₂, (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd)
    (hW0 : W r = τ 0 (ξ + r • z')) (hW1 : W (-r) = τ 1 (ξ + r • z'))
    (hdw : IntegrableOn (fun s => (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd) (Ioo (-r) r)) :
    (∫ s in Ioo (-r) r,
        s8NFFaceDensity Γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * ∑ i : Fin 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ i z' := by
  have hpath := section3NF_fibre_path_continuous Q z'
  have hζ' : Continuous (fun s => (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s))))
      (section3NFVert Q)) :=
    ((hζ.continuous_fderiv one_ne_zero).comp hpath).clm_apply continuous_const
  simp_rw [s8NFFaceDensity_fibre hr.ne' Γ h g Q ξ ζ w Dw z']
  refine (section3NF_fibre_ibp hr (H0 := g 0 (ξ + r • z')) (H1 := g 1 (ξ + r • z'))
    (ζf := fun s => ζ (Q.symm (WithLp.toLp 2 (z', s))))
    (ζf' := fun s => (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q))
    (fw := fun s => w (Q.symm (WithLp.toLp 2 (z', s))))
    (dw := fun s => (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd)
    (fun s => section3NF_fibre_hasDerivAt Q hζ z' s) hζ' hdw hWc hWftc hWae).trans ?_
  simp only [Fin.sum_univ_two, section3NFFaceTerm, s8NFWeighted, hW0, hW1, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  ring

end PaperFormalization.Internal

end
