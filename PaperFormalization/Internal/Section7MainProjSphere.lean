module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section5SphereMass
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 1: sphere integrals at a fixed radius

At `r ∈ (0,1)` the sphere averages of the polar integrands are the first modes:
`∫ V(rθ)(rθ)₁ m(|rθ|²) dP = r m(r²) W(r)` and
`∫ (−∇Φ(rθ)·F(rθ) + G(rθ)Φ(rθ)) dP = −2r²η′(r²) a(r) − η(r²) f(r) + r η(r²) g(r)`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_norm_smul_sphere {d : ℕ} (r : ℝ) (hr : 0 < r) (θ : EuclideanSpace ℝ (Fin d))
    (hθ : ‖θ‖ = 1) : ‖r • θ‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]

theorem section7_proj_sphere_L (n : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ n - 1) (m : ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (r : ℝ) (hr : 0 < r) :
    ∫ θ, V (r • θ) * ((r • θ) (t7j1 n hn) * m (‖r • θ‖ ^ 2))
        ∂(section5SphereProbability (n - 1) hd 1 zero_lt_one) =
      r * m (r ^ 2) * t7p_mode n hn V r := by
  have hnorm := section7_proj_sphere_ae_norm (n - 1) hd
  calc
    _ = ∫ θ, (r * m (r ^ 2)) * (V (r • θ) * θ (t7j1 n hn))
        ∂(section5SphereProbability (n - 1) hd 1 zero_lt_one) := by
      apply integral_congr_ae
      filter_upwards [hnorm] with θ hθ
      rw [section7_proj_norm_smul_sphere r hr θ hθ, PiLp.smul_apply, smul_eq_mul]
      ring
    _ = r * m (r ^ 2) * t7p_mode n hn V r := by
      rw [integral_const_mul]
      rfl

theorem section7_proj_sphere_integrable {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (hnorm : ∀ᵐ θ ∂P, ‖θ‖ = 1) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm : Measurable h) (M : ℝ) (hb : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → |h θ| ≤ M) :
    Integrable h P :=
  Integrable.of_bound hm.aestronglyMeasurable M (by
    filter_upwards [hnorm] with θ hθ
    rw [Real.norm_eq_abs]
    exact hb θ hθ)

theorem section7_proj_sphere_R (n : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ n - 1) (η : ℝ → ℝ)
    (hηD : Differentiable ℝ η)
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hFm : StronglyMeasurable F)
    (hGm : StronglyMeasurable G) (M : ℝ)
    (hbd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, ‖F t‖ ≤ M ∧ |G t| ≤ M)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ θ, (-(fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn))
          (r • θ) (F (r • θ))) + G (r • θ) * (η (‖r • θ‖ ^ 2) * (r • θ) (t7j1 n hn)))
        ∂(section5SphereProbability (n - 1) hd 1 zero_lt_one) =
      -(2 * r ^ 2 * deriv η (r ^ 2)) * t7p_modeRad n hn F r - η (r ^ 2) * t7p_meanFst n hn F r +
        r * η (r ^ 2) * t7p_mode n hn G r := by
  have : IsProbabilityMeasure (section5SphereProbability (n - 1) hd 1 zero_lt_one) :=
    ⟨(section5_sphere_mass (n - 1) hd 1 zero_lt_one).2.2⟩
  have hnorm := section7_proj_sphere_ae_norm (n - 1) hd
  set j := t7j1 n hn
  set P := section5SphereProbability (n - 1) hd 1 zero_lt_one
  have hcm : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => θ j) :=
    (section7_proj_coord_contDiff j).continuous.measurable
  have hsm : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => r • θ) :=
    (continuous_const_smul r).measurable
  have hFr : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => F (r • θ)) :=
    hFm.measurable.comp hsm
  have hGr : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => G (r • θ)) :=
    hGm.measurable.comp hsm
  have hin : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 →
      r • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
    intro θ hθ
    rw [mem_ball_zero_iff, section7_proj_norm_smul_sphere r hr.1 θ hθ]
    exact hr.2
  have hcoord1 : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 → |θ j| ≤ 1 := by
    intro θ hθ
    have := PiLp.norm_apply_le θ j
    rw [Real.norm_eq_abs, hθ] at this
    exact this
  have hX1 : Integrable (fun θ => inner ℝ θ (F (r • θ)) * θ j) P := by
    refine section7_proj_sphere_integrable P hnorm _ ((Measurable.inner measurable_id hFr).mul hcm) M ?_
    intro θ hθ
    have h1 := abs_real_inner_le_norm θ (F (r • θ))
    have h2 := (hbd _ (hin θ hθ)).1
    have h3 := hcoord1 θ hθ
    rw [hθ, one_mul] at h1
    rw [abs_mul]
    calc |inner ℝ θ (F (r • θ))| * |θ j| ≤ ‖F (r • θ)‖ * 1 :=
          mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg _)
      _ ≤ M := by linarith
  have hX2 : Integrable (fun θ => F (r • θ) j) P := by
    refine section7_proj_sphere_integrable P hnorm _
      ((section7_proj_coord_contDiff j).continuous.measurable.comp hFr) M ?_
    intro θ hθ
    have h1 := PiLp.norm_apply_le (F (r • θ)) j
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hbd _ (hin θ hθ)).1
  have hX3 : Integrable (fun θ => G (r • θ) * θ j) P := by
    refine section7_proj_sphere_integrable P hnorm _ (hGr.mul hcm) M ?_
    intro θ hθ
    have h2 := (hbd _ (hin θ hθ)).2
    have h3 := hcoord1 θ hθ
    rw [abs_mul]
    calc |G (r • θ)| * |θ j| ≤ |G (r • θ)| * 1 :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ M := by linarith
  set c1 := -(2 * r ^ 2 * deriv η (r ^ 2))
  set c2 := -η (r ^ 2)
  set c3 := r * η (r ^ 2)
  have h12 : Integrable (fun θ => c1 * (inner ℝ θ (F (r • θ)) * θ j) + c2 * F (r • θ) j) P :=
    (hX1.const_mul c1).add (hX2.const_mul c2)
  calc
    _ = ∫ θ, ((c1 * (inner ℝ θ (F (r • θ)) * θ j) + c2 * F (r • θ) j) +
          c3 * (G (r • θ) * θ j)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hnorm] with θ hθ
      rw [section7_proj_radial_fderiv η hηD (fun x => x j)
          ((section7_proj_coord_contDiff j).differentiable (by simp)),
        section7_proj_fderiv_coord, section7_proj_norm_smul_sphere r hr.1 θ hθ,
        real_inner_smul_left, PiLp.smul_apply, smul_eq_mul]
      simp only [c1, c2, c3]
      ring
    _ = c1 * t7p_modeRad n hn F r + c2 * t7p_meanFst n hn F r + c3 * t7p_mode n hn G r := by
      rw [integral_add h12 (hX3.const_mul c3), integral_add (hX1.const_mul c1) (hX2.const_mul c2),
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    _ = _ := by ring

end PaperFormalization.Internal

end
