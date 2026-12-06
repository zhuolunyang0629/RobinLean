module

public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Inward orthogonal coordinates and the squared-distance identity for the unit disk. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

noncomputable def dongli_plane_split : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2 := by
  have hd : Module.finrank ℝ (dongli_Y 2) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (dongli_E (2 - 1) × ℝ)).finrank_eq]
    simp
  exact ((stdOrthonormalBasis ℝ (dongli_Y 2)).reindex (finCongr hd)).repr.symm

theorem dongli_disk_inward_coordinates (x : dongli_E 2) (hx : ‖x‖ = 1) :
    ∃ Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2,
      Q x = WithLp.toLp 2 (0, (-1 : ℝ)) := by
  let e : dongli_Y 2 := WithLp.toLp 2 (0, (-1 : ℝ))
  have he : ‖e‖ = 1 := by
    simp [e]
  let w := dongli_plane_split.symm e
  have hn : ‖x‖ = ‖w‖ := by rw [hx, LinearIsometryEquiv.norm_map, he]
  refine ⟨(Submodule.reflection (ℝ ∙ (x - w))ᗮ).trans dongli_plane_split, ?_⟩
  change dongli_plane_split ((Submodule.reflection (ℝ ∙ (x - w))ᗮ) x) = e
  rw [Submodule.reflection_sub hn]
  exact dongli_plane_split.apply_symm_apply e

theorem dongli_disk_norm_sq (x z : dongli_E 2)
    (Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2)
    (hx : Q x = WithLp.toLp 2 (0, (-1 : ℝ))) :
    ‖z‖ ^ 2 = ‖(Q (z - x)).ofLp.1‖ ^ 2 + ((Q (z - x)).ofLp.2 - 1) ^ 2 := by
  have hQ : Q z = Q (z - x) + Q x := by rw [map_sub, sub_add_cancel]
  rw [← Q.norm_map z, hQ, WithLp.prod_norm_sq_eq_of_L2, hx]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, add_zero, Real.norm_eq_abs, sq_abs]
  ring

theorem dongli_disk_shifted_boundary (x : dongli_E 2)
    (Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2)
    (hx : Q x = WithLp.toLp 2 (0, (-1 : ℝ))) (δ : ℝ) :
    Q (x - (1 - δ) • x) = WithLp.toLp 2 (0, -δ) := by
  rw [map_sub, map_smul, hx]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp
  · change (-1 : ℝ) - (1 - δ) * (-1) = -δ
    ring

theorem dongli_disk_shifted_norm_sq (x z : dongli_E 2)
    (Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2)
    (hx : Q x = WithLp.toLp 2 (0, (-1 : ℝ))) (δ : ℝ) :
    ‖z‖ ^ 2 = ‖(Q (z - (1 - δ) • x)).ofLp.1‖ ^ 2 +
      (δ + (Q (z - (1 - δ) • x)).ofLp.2 - 1) ^ 2 := by
  have hQ : Q z = Q (z - (1 - δ) • x) + Q ((1 - δ) • x) := by
    rw [map_sub, sub_add_cancel]
  rw [← Q.norm_map z, hQ, WithLp.prod_norm_sq_eq_of_L2, map_smul, hx]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd,
    WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_zero, add_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

end PaperFormalization.Internal

end
