module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsPlaneNormBound
public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsUniformData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The uniform plane I02 weighted-data bound -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The plane I02 bound, with one constant chosen before
ε and γ (in fact before s as well). -/
theorem section5_linfty_i02_plane_exists_weighted_norm_bound
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      1 ≤ ε → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
        (F : E 2 → E 2) (G : E 2 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
          section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E 2) 1)
  exact section5_linfty_i02_plane_exists_normalized_norm_bound.elim fun S hSob =>
    hSob.2.elim fun D hD =>
    (section5_linfty_i02_exists_scalar_norm_constant 2 (by norm_num) σ hσ).elim fun CG hCG => by
      have hS : 0 ≤ (S : ℝ) := S.coe_nonneg
      let V := (m.real Set.univ) ^ (1 / 6 : ℝ)
      have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
      let H := ((S : ℝ) + 1) * (2 * (V + 1) + ((S : ℝ) + 1) * CG)
      let C := D * H
      have hS1 : 0 < (S : ℝ) + 1 := add_pos_of_nonneg_of_pos hS zero_lt_one
      have hH : 0 < H := mul_pos hS1
        (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hV zero_lt_one)) (mul_nonneg hS1.le hCG.1.le))
      have hC : 0 < C := mul_pos hD.1 hH
      have hCF : 2 * (S : ℝ) * V ≤ H := by
        calc
          2 * (S : ℝ) * V ≤ ((S : ℝ) + 1) * (2 * (V + 1)) := by nlinarith only [hS, hV]
          _ ≤ H := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_nonneg hS1.le hCG.1.le)) hS1.le
      have hCG' : (S : ℝ) * ((S : ℝ) * CG) ≤ H := by
        calc
          (S : ℝ) * ((S : ℝ) * CG) ≤ ((S : ℝ) + 1) * (((S : ℝ) + 1) * CG) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hCG.1.le)
              (mul_nonneg hS hCG.1.le) hS1.le
          _ ≤ ((S : ℝ) + 1) * (2 * (V + 1) + ((S : ℝ) + 1) * CG) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg hV zero_le_one))) hS1.le
      refine ⟨C, hC, ?_⟩
      intro ε γ s hε hγ hε1 hs u F G hu0 hu hF hG
      let MF := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal
      let MG := (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
      let NF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
      let NG := (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal
      have hMF : 0 ≤ MF := ENNReal.toReal_nonneg
      have hMG : 0 ≤ MG := ENNReal.toReal_nonneg
      have hNF : NF ≤ 2 * MF := by
        have hb := (section5_linfty_i02_forcing_memLp_top 2 (by norm_num) ε σ s
          hε hε1 hσ hs F hu.1 hF).2
        have h2MF : 0 ≤ 2 * MF := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMF
        have hi : NF ≤ (ENNReal.ofReal (2 * MF)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
        rw [ENNReal.toReal_ofReal h2MF] at hi
        exact hi
      have hNG : NG ≤ CG * MG := hCG.2 ε s hε hε1 hs G hu.2.1 hG
      have hbound := hD.2 ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
      have hT : D * ((S : ℝ) * (NF * V + (S : ℝ) * NG)) ≤ C * (MF + MG) := by
        calc
          D * ((S : ℝ) * (NF * V + (S : ℝ) * NG)) ≤ D * ((S : ℝ) * ((2 * MF) * V + (S : ℝ) * (CG * MG))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right hNF hV) (mul_le_mul_of_nonneg_left hNG hS)) hS) hD.1.le
          _ ≤ D * (H * (MF + MG)) := by
            apply mul_le_mul_of_nonneg_left _ hD.1.le
            have hf := mul_le_mul_of_nonneg_right hCF hMF
            have hg := mul_le_mul_of_nonneg_right hCG' hMG
            nlinarith only [hf, hg]
          _ = C * (MF + MG) := by dsimp only [C]; ring
      calc
        eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal (D * ((S : ℝ) * (NF * V + (S : ℝ) * NG))) := hbound
        _ ≤ ENNReal.ofReal (C * (MF + MG)) := ENNReal.ofReal_le_ofReal hT
        _ = _ := by
          dsimp only [MF, MG]
          rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hMF hMG,
            ENNReal.ofReal_toReal hF.ne, ENNReal.ofReal_toReal hG.ne]

end PaperFormalization.Internal

end
