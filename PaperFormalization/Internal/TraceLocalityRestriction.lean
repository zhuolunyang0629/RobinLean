module

public import PaperFormalization.Frozen.H1Subspace
import PaperFormalization.Internal.H1Restriction
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Tactic.NormNum

/-!
# Continuous restriction of H¹ graph pairs

Measure domination gives a contraction between L² spaces preserving ambient
representatives. Applying it to both coordinates preserves the weak-gradient
relation and gives a contraction between the actual H¹ graph spaces.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Measure domination induces an L² contraction with the same a.e. representatives. -/
theorem exists_lp_restriction_clm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} (hμν : μ ≤ ν) :
    ∃ R : Lp E 2 ν →L[ℝ] Lp E 2 μ,
      ‖R‖ ≤ 1 ∧ ∀ u, (R u : α → E) =ᵐ[μ] u := by
  have h : μ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using hμν
  refine ⟨Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) h, ?_, ?_⟩
  · simpa only [ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2)
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) h)
  · exact Lp.coeFn_LpToLpOfMeasureLeSMul _ _

/-- Restriction of both weak-gradient coordinates is an H¹ contraction. -/
theorem exists_h1_restriction_clm
    {n : ℕ} {W Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWΩ : W ≤ Ω) :
    ∃ R : ↥(h1_subspace Ω) →L[ℝ] ↥(h1_subspace W),
      ‖R‖ ≤ 1 ∧ ∀ u,
        ((R u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set _)] u.val.fst ∧
        ((R u).val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[volume.restrict (W : Set _)] u.val.snd := by
  have hm := Measure.restrict_mono_set volume hWΩ
  exact (exists_lp_restriction_clm (E := ℝ) hm).elim fun S hS =>
    (exists_lp_restriction_clm (E := EuclideanSpace ℝ (Fin n)) hm).elim fun G hG => by
      let L := ((S.toLinearMap.prodMap G.toLinearMap).withLpMap 2).comp
        (h1_subspace Ω).toSubmodule.subtype
      have hL (u : h1_subspace Ω) : has_weak_gradient_on W (L u).fst (L u).snd :=
        (has_weak_gradient_on_congr_ae (hS.2 u.val.fst) (hG.2 u.val.snd)).mpr
          (has_weak_gradient_on_mono u.property hWΩ)
      let R₀ := L.codRestrict (h1_subspace W).toSubmodule hL
      have hb (u : h1_subspace Ω) : ‖R₀ u‖ ≤ 1 * ‖u‖ := by
        rw [one_mul]
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖L u‖ ^ 2 ≤ ‖u.val‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _ |>.trans (by simpa using mul_le_mul_of_nonneg_right hS.1 (norm_nonneg u.val.fst))) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _ |>.trans (by simpa using mul_le_mul_of_nonneg_right hG.1 (norm_nonneg u.val.snd))) 2)
      refine ⟨R₀.mkContinuous 1 hb, LinearMap.mkContinuous_norm_le _ (by norm_num) _, ?_⟩
      intro u
      exact ⟨hS.2 u.val.fst, hG.2 u.val.snd⟩

end PaperFormalization.Internal

end
