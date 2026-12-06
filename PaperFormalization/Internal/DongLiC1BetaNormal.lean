module

public import PaperFormalization.Internal.DongLiC1BetaScale
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

/-- Rotate the Riesz normal of a nonzero linear functional onto the positive vertical axis. -/
theorem dongli_c1beta_normal_coordinates {d : ℕ} (hd : 1 ≤ d)
    (L : dongli_E d →L[ℝ] ℝ) (_hL : 1 ≤ ‖L‖) :
    ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
      ∀ z, L z = ‖L‖ * (Q z).ofLp.2 := by
  obtain ⟨Q₀⟩ := dongli_c1beta_coordinates_exist hd
  let v := (InnerProductSpace.toDual ℝ (dongli_E d)).symm L
  let e : dongli_Y d := WithLp.toLp 2 (0, (1 : ℝ))
  let w := ‖L‖ • Q₀.symm e
  have he : ‖e‖ = 1 := by simp [e]
  have hv : ‖v‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (dongli_E d)).symm.norm_map L
  have hn : ‖v‖ = ‖w‖ := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg L),
      Q₀.symm.norm_map, he, mul_one, hv]
  let Q := (Submodule.reflection (ℝ ∙ (v - w))ᗮ).trans Q₀
  have hQ : Q v = ‖L‖ • e := by
    change Q₀ ((Submodule.reflection (ℝ ∙ (v - w))ᗮ) v) = ‖L‖ • e
    rw [Submodule.reflection_sub hn]
    simp only [w, map_smul, Q₀.apply_symm_apply]
  refine ⟨Q, fun z => ?_⟩
  calc
    L z = inner ℝ v z := (InnerProductSpace.toDual_symm_apply).symm
    _ = inner ℝ (Q v) (Q z) := (Q.inner_map_map v z).symm
    _ = ‖L‖ * (Q z).ofLp.2 := by
      rw [hQ]
      simp [e, WithLp.prod_inner_apply, mul_comm]

/-- The differential of t-f(y) has norm at least one and admits inward orthogonal coordinates. -/
theorem dongli_c1beta_graph_normal_coordinates {d : ℕ} (hd : 1 ≤ d)
    (Q₀ : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) (D : dongli_E (d - 1) →L[ℝ] ℝ) :
    ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d, ∃ c : ℝ, 1 ≤ c ∧
      ∀ z, (Q₀ z).ofLp.2 - D (Q₀ z).ofLp.1 = c * (Q z).ofLp.2 := by
  let A : dongli_E d →L[ℝ] dongli_E (d - 1) :=
    (WithLp.fstL 2 ℝ (dongli_E (d - 1)) ℝ).comp Q₀.toContinuousLinearEquiv.toContinuousLinearMap
  let B : dongli_E d →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ (dongli_E (d - 1)) ℝ).comp Q₀.toContinuousLinearEquiv.toContinuousLinearMap
  let L := B - D.comp A
  have hL : 1 ≤ ‖L‖ := by
    let v := Q₀.symm (WithLp.toLp 2 (0, (1 : ℝ)))
    have hv : ‖v‖ = 1 := by simp [v]
    have hval : L v = 1 := by simp [L, A, B, v]
    have hh := L.le_opNorm v
    rw [hv, hval, Real.norm_eq_abs, abs_one, mul_one] at hh
    exact hh
  exact (dongli_c1beta_normal_coordinates hd L hL).elim fun Q hQ =>
    ⟨Q, ‖L‖, hL, hQ⟩
end PaperFormalization.Internal

end
