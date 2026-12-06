module

public import PaperFormalization.Internal.Section2RegHelpersSeparatedExtensionLp
public import PaperFormalization.Internal.Section2RegHelpersSeparatedExtensionWeakProof
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import PaperFormalization.Internal.Section2PhaseBoundaryLemmas
import PaperFormalization.Internal.WeakGradientBasic

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Extend one of two separated H¹ components by zero, contractively. -/
theorem section2_h1_zero_extend_one
    {n : ℕ} (hn : 2 ≤ n) (D : Fin 2 → O n) (i : Fin 2)
    (_hDi : Bornology.IsBounded (D i : Set (E n)))
    (_hLi : Geometry.has_lipschitz_boundary (D i))
    (hgap : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (E n)),
      ∀ y ∈ (D 1 : Set (E n)), η ≤ dist x y) :
    let V : O n := D 0 ⊔ D 1
    ∃ Z : ↥(h1_subspace (D i)) →L[ℝ] ↥(h1_subspace V),
      ‖Z‖ ≤ 1 ∧
      ∀ w : ↥(h1_subspace (D i)),
        ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D i : Set (E n))]
          (w.val.fst : E n → ℝ) ∧
        ((Z w).val.snd : E n → E n) =ᵐ[volume.restrict (D i : Set (E n))]
          (w.val.snd : E n → E n) ∧
        ∀ j : Fin 2, j ≠ i →
          ((Z w).val.fst : E n → ℝ) =ᵐ[volume.restrict (D j : Set (E n))]
            (fun _ => 0) ∧
          ((Z w).val.snd : E n → E n) =ᵐ[volume.restrict (D j : Set (E n))]
            (fun _ => 0) := by
  classical
  dsimp only
  let V : O n := D 0 ⊔ D 1
  have hD : ∀ j : Fin 2, (D j : Set (E n)) ⊆ (V : Set (E n)) := by
    intro j
    fin_cases j <;> simp [V]
  let S : Lp ℝ 2 (volume.restrict (D i : Set (E n))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (V : Set (E n))) :=
    section2_lp_zero_extend (D i) V (hD i) ℝ
  let G : Lp (E n) 2 (volume.restrict (D i : Set (E n))) →L[ℝ]
      Lp (E n) 2 (volume.restrict (V : Set (E n))) :=
    section2_lp_zero_extend (D i) V (hD i) (E n)
  let L : ↥(h1_subspace (D i)) →ₗ[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict (V : Set (E n))) ×
        Lp (E n) 2 (volume.restrict (V : Set (E n)))) :=
    ((S.toLinearMap.prodMap G.toLinearMap).withLpMap 2).comp
      (h1_subspace (D i)).toSubmodule.subtype
  have hSbound : ‖S‖ ≤ 1 := section2_lp_zero_extend_norm_le (D i) V (hD i) ℝ
  have hGbound : ‖G‖ ≤ 1 := section2_lp_zero_extend_norm_le (D i) V (hD i) (E n)
  have hSle (f : Lp ℝ 2 (volume.restrict (D i : Set (E n)))) :
      ‖S f‖ ≤ ‖f‖ := by
    calc
      ‖S f‖ ≤ ‖S‖ * ‖f‖ := S.le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hSbound (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  have hGle (f : Lp (E n) 2 (volume.restrict (D i : Set (E n)))) :
      ‖G f‖ ≤ ‖f‖ := by
    calc
      ‖G f‖ ≤ ‖G‖ * ‖f‖ := G.le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hGbound (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  have hbound (u : ↥(h1_subspace (D i))) : ‖L u‖ ≤ ‖u‖ := by
    change ‖WithLp.toLp 2 (S u.val.fst, G u.val.snd)‖ ≤ ‖u.val‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (hSle u.val.fst) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hGle u.val.snd) 2)
  have hsub (u : ↥(h1_subspace (D i))) : L u ∈ (h1_subspace V).toSubmodule := by
    change has_weak_gradient_on V
      ((S u.val.fst : Lp ℝ 2 (volume.restrict (V : Set (E n)))) : E n → ℝ)
      ((G u.val.snd : Lp (E n) 2 (volume.restrict (V : Set (E n)))) : E n → E n)
    have hscalar :
        ((S u.val.fst : Lp ℝ 2 (volume.restrict (V : Set (E n)))) : E n → ℝ) =ᵐ[
          volume.restrict (V : Set (E n))]
          (D i : Set (E n)).indicator (u.val.fst : E n → ℝ) := by
      simpa only [S] using
        section2_lp_zero_extend_apply_ae (D i) V (hD i) ℝ u.val.fst
    have hvector :
        ((G u.val.snd : Lp (E n) 2 (volume.restrict (V : Set (E n)))) : E n → E n) =ᵐ[
          volume.restrict (V : Set (E n))]
          (D i : Set (E n)).indicator (u.val.snd : E n → E n) := by
      simpa only [G] using
        section2_lp_zero_extend_apply_ae (D i) V (hD i) (E n) u.val.snd
    exact (has_weak_gradient_on_congr_ae hscalar hvector).mpr
      (section2_h1_zero_extend_weak D i hgap u)
  let Z := (L.codRestrict (h1_subspace V).toSubmodule hsub).mkContinuous 1
    (by intro u; change ‖L u‖ ≤ 1 * ‖u‖; simpa only [one_mul] using hbound u)
  refine ⟨Z, ?_, ?_⟩
  · exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  · intro w
    refine ⟨?_, ?_, ?_⟩
    · change ((S w.val.fst : Lp ℝ 2 (volume.restrict (V : Set (E n)))) : E n → ℝ) =ᵐ[
        volume.restrict (D i : Set (E n))] (w.val.fst : E n → ℝ)
      have hae := section2_lp_zero_extend_apply_ae (D i) V (hD i) ℝ w.val.fst
      have hae' := hae.filter_mono (ae_mono (Measure.restrict_mono (hD i) le_rfl))
      filter_upwards [hae', ae_restrict_mem (D i).isOpen.measurableSet] with x hx hxi
      simpa only [Set.indicator_of_mem hxi] using hx
    · change ((G w.val.snd : Lp (E n) 2 (volume.restrict (V : Set (E n)))) :
        E n → E n) =ᵐ[volume.restrict (D i : Set (E n))] (w.val.snd : E n → E n)
      have hae := section2_lp_zero_extend_apply_ae (D i) V (hD i) (E n) w.val.snd
      have hae' := hae.filter_mono (ae_mono (Measure.restrict_mono (hD i) le_rfl))
      filter_upwards [hae', ae_restrict_mem (D i).isOpen.measurableSet] with x hx hxi
      simpa only [Set.indicator_of_mem hxi] using hx
    · intro j hji
      have hdisj : Disjoint (D i : Set (E n)) (D j : Set (E n)) := by
        have hcl := phase_closure_inclusions_disjoint_helper D hgap
        fin_cases i <;> fin_cases j
        · exact (hji rfl).elim
        · exact hcl.mono subset_closure subset_closure
        · exact hcl.symm.mono subset_closure subset_closure
        · exact (hji rfl).elim
      have hnot (x : E n) (hxj : x ∈ (D j : Set (E n))) : x ∉ (D i : Set (E n)) := by
        intro hxi
        exact Set.disjoint_left.mp hdisj hxi hxj
      refine ⟨?_, ?_⟩
      · change ((S w.val.fst : Lp ℝ 2 (volume.restrict (V : Set (E n)))) : E n → ℝ) =ᵐ[
          volume.restrict (D j : Set (E n))] (fun _ => 0)
        have hae := section2_lp_zero_extend_apply_ae (D i) V (hD i) ℝ w.val.fst
        have hae' := hae.filter_mono (ae_mono (Measure.restrict_mono (hD j) le_rfl))
        filter_upwards [hae', ae_restrict_mem (D j).isOpen.measurableSet] with x hx hxj
        simpa only [Set.indicator_of_notMem (hnot x hxj)] using hx
      · change ((G w.val.snd : Lp (E n) 2 (volume.restrict (V : Set (E n)))) :
          E n → E n) =ᵐ[volume.restrict (D j : Set (E n))] (fun _ => 0)
        have hae := section2_lp_zero_extend_apply_ae (D i) V (hD i) (E n) w.val.snd
        have hae' := hae.filter_mono (ae_mono (Measure.restrict_mono (hD j) le_rfl))
        filter_upwards [hae', ae_restrict_mem (D j).isOpen.measurableSet] with x hx hxj
        simpa only [Set.indicator_of_notMem (hnot x hxj)] using hx

end PaperFormalization.Internal

end
