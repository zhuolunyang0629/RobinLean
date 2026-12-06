module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section7MainProjWeakIBP
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 1, Cartesian step: pointwise identities

`Φ(t) = η(|t|²) t₁`, `a(s) = 2(ε+s)η′(s)`, `b(s) = (ε+s)η(s)`:
`∇Φ·((ε+|t|²) y) = a(|t|²) t₁ ⟪t,y⟫ + b(|t|²) ⟪e₁,y⟫` and
`(∇(a t₁)·t + d a t₁) + ∂₁ b − 2γ⁻¹ Φ = t₁ m(|t|²)` (`d = n − 1`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Replacing `f` by `V` a.e. on `B` in a product with a factor vanishing off `B`. -/
theorem section7_proj_ae_mul {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {f V h : EuclideanSpace ℝ (Fin d) → ℝ} (hfV : f =ᵐ[volume.restrict B] V)
    (hh : ∀ x ∉ B, h x = 0) :
    (fun x => f x * h x) =ᵐ[volume] (fun x => V x * h x) := by
  have h1 := (ae_restrict_iff' hB).mp hfV
  filter_upwards [h1] with x hx
  by_cases hxB : x ∈ B
  · rw [hx hxB]
  · simp [hh x hxB]

/-- The flux of `Φ`: `∇Φ·((ε+|x|²) y) = a(|x|²) x₁ ⟪x,y⟫ + b(|x|²) ⟪e₁,y⟫`. -/
theorem section7_proj_point_flux {d : ℕ} (j : Fin d) (ε : ℝ) (η : ℝ → ℝ) (hη : Differentiable ℝ η)
    (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => η (‖x‖ ^ 2) * x j) x ((ε + 1 * ‖x‖ ^ 2) • y) =
      (2 * (ε + ‖x‖ ^ 2) * deriv η (‖x‖ ^ 2)) * x j * inner ℝ x y +
        ((ε + ‖x‖ ^ 2) * η (‖x‖ ^ 2)) * 1 * inner ℝ (EuclideanSpace.single j (1 : ℝ)) y := by
  rw [section7_proj_radial_fderiv η hη (fun x => x j)
    ((section7_proj_coord_contDiff j).differentiable (by simp)) x, section7_proj_fderiv_coord]
  simp only [inner_smul_right, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
    map_one, one_mul]
  ring

/-- The pointwise divergence identity. -/
theorem section7_proj_point_div {d : ℕ} (j : Fin d) (n : ℕ) (hdn : (d : ℝ) = n - 1) (ε γ : ℝ)
    (η a b : ℝ → ℝ) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hav : ∀ s, a s = 2 * (ε + s) * deriv η s) (hbv : ∀ s, b s = (ε + s) * η s)
    (hda : ∀ s, deriv a s = 2 * deriv η s + 2 * (ε + s) * deriv (deriv η) s)
    (hdb : ∀ s, deriv b s = η s + (ε + s) * deriv η s)
    (x : EuclideanSpace ℝ (Fin d)) (fx : ℝ) :
    (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => a (‖x‖ ^ 2) * x j) x x +
        (d : ℝ) * (a (‖x‖ ^ 2) * x j)) * fx +
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => b (‖x‖ ^ 2) * 1) x
        (EuclideanSpace.single j (1 : ℝ)) * fx -
      2 * γ⁻¹ * fx * (η (‖x‖ ^ 2) * x j) =
    fx * (x j * section7_proj_m n ε γ η (‖x‖ ^ 2)) := by
  rw [section7_proj_radial_fderiv a ha (fun x => x j)
      ((section7_proj_coord_contDiff j).differentiable (by simp)) x x,
    section7_proj_radial_fderiv b hb (fun _ => (1 : ℝ)) (differentiable_const _) x,
    section7_proj_fderiv_coord, hda, hdb, hav, hbv, hdn]
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, one_mul,
    fderiv_const_apply, ContinuousLinearMap.zero_apply, section7_proj_m]
  simp only [starRingEnd_apply, star_trivial]
  ring

end PaperFormalization.Internal

end
