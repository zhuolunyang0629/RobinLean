module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsEnergy
public import PaperFormalization.Internal.Section5LinftyBoundH10SobolevPlane
import PaperFormalization.Internal.Section5LinftyBoundLevelSetHolder
import PaperFormalization.Internal.Section5LinftyBoundLevelSetPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The source-only I02 truncation norm in dimension two -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The source-only plane I02 truncation estimate with measure exponent 1/3. -/
theorem section5_linfty_i02_plane_truncation_norm :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 2) 1, Metric.isOpen_ball⟩ : O 2)))
        (F : E 2 → E 2) (G : E 2 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ (k : ℝ), 0 ≤ k →
      let m := volume.restrict (Metric.ball (0 : E 2) 1)
      let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
      let MG := (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal
      MemLp (fun x => max (u.val.fst x - k) 0) 6 m ∧
      (eLpNorm (fun x => max (u.val.fst x - k) 0) 6 m).toReal ≤
        (S : ℝ) * (MF * (m.real Set.univ) ^ (1 / 6 : ℝ) + (S : ℝ) * MG) *
          (m.real {x | k < u.val.fst x}) ^ (1 / 3 : ℝ) := by
  classical
  let B : O 2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m := volume.restrict (Metric.ball (0 : E 2) 1)
  have hmFinite : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (B : Set (E 2))) := by
    simpa only [B, m, TopologicalSpace.Opens.coe_mk] using hmFinite
  exact (section5_linfty_h10_sobolev_plane B).elim fun S hS => by
    refine ⟨S, hS.1, ?_⟩
    intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG k hk
    let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
    let MG := (eLpNorm (fun x => ε⁻¹ * G x) 2 m).toReal
    let A := {x : E 2 | k < u.val.fst x}
    let a := m.real A
    let V := m.real Set.univ
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hroot : 0 ≤ a ^ (1 / 3 : ℝ) := Real.rpow_nonneg ha _
    have hAV : a ≤ V := ENNReal.toReal_mono (measure_lt_top m Set.univ).ne
      (measure_mono (Set.subset_univ A))
    have hpower := section5_linfty_measure_half_le_third a V ha hAV
    have hA : MeasurableSet A := measurableSet_lt measurable_const
      (Lp.stronglyMeasurable u.val.fst).measurable
    have hAfin : m A < ⊤ := measure_lt_top m A
    let F₀ := fun x => ε⁻¹ • F x
    let G₀ := fun x => ε⁻¹ * G x
    have hFT := (section5_linfty_i02_forcing_memLp_top 2 (by norm_num) ε σ s
      hε hε1 hσ hs F hu.1 hF).1
    have hdata := section5_linfty_i02_data_memLp_two 2 (by norm_num) ε γ σ s
      hε hε1 hγ hσ hs u F G hu hF hG
    have hF2 : MemLp F₀ 2 m := hdata.1.const_smul ε⁻¹
    have hG2 : MemLp G₀ 2 m := hdata.2.const_smul ε⁻¹
    exact (section5_linfty_i02_truncation_energy 2 (by norm_num) ε γ σ s hε hε1 hγ hσ hs
      u F G hu0 hu hF hG k hk).elim fun v hv => by
      let X := ‖v.val.snd‖
      let W := (eLpNorm v.val.fst 6 m).toReal
      have hSob : eLpNorm v.val.fst 6 m ≤ (S : ℝ≥0∞) * eLpNorm v.val.snd 2 m := by
        simpa only [B, m, TopologicalSpace.Opens.coe_mk] using hS.2 v hv.1
      have hVq : MemLp v.val.fst 6 m :=
        lt_of_le_of_lt hSob (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top _))
      have hnormGrad : (eLpNorm v.val.snd 2 m).toReal = X := by
        simpa only [X, m, TopologicalSpace.Opens.coe_mk] using (Lp.norm_def v.val.snd).symm
      have hWX : W ≤ (S : ℝ) * X := by
        have hfinit : (S : ℝ≥0∞) * eLpNorm v.val.snd 2 m ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.coe_ne_top
            (show eLpNorm v.val.snd 2 m ≠ ⊤ from Lp.eLpNorm_ne_top _)
        have h : (eLpNorm v.val.fst 6 m).toReal ≤
            ((S : ℝ≥0∞) * eLpNorm v.val.snd 2 m).toReal := ENNReal.toReal_mono hfinit hSob
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hnormGrad] at h
        exact h
      have hsupp : ∀ᵐ x ∂m, x ∉ A → v.val.fst x = 0 := by
        filter_upwards [hv.2.1] with x hx hmem
        rw [hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hmem))]
      have hgsupp : ∀ᵐ x ∂m, x ∉ A → ‖v.val.snd x‖ = 0 := by
        filter_upwards [hv.2.2.1] with x hx hmem
        rw [hx, ite_eq_right (show ¬k < u.val.fst x from hmem), norm_zero]
      have hflux : (∫ x, inner ℝ (F₀ x) (v.val.snd x) ∂m) ≤
          MF * X * (V ^ (1 / 6 : ℝ) * a ^ (1 / 3 : ℝ)) := by
        have hfluxI : Integrable (fun x => inner ℝ (F₀ x) (v.val.snd x)) m :=
          (L2.integrable_inner (𝕜 := ℝ) (hF2.toLp F₀) v.val.snd).congr (by
            filter_upwards [hF2.coeFn_toLp] with x hx
            rw [hx])
        have hnormI := hF2.norm.integrable_mul (Lp.memLp v.val.snd).norm
        have hholder := section5_linfty_level_set_holder m A hA hAfin ∞ 2
          (fun x => ‖F₀ x‖) (fun x => ‖v.val.snd x‖) hFT.norm (Lp.memLp v.val.snd).norm hgsupp
        rw [eLpNorm_norm F₀ hF2.aestronglyMeasurable,
          eLpNorm_norm (μ := m) (p := (2 : ℝ≥0∞)) v.val.snd
            (show AEStronglyMeasurable (v.val.snd : E 2 → E 2) m from Lp.aestronglyMeasurable _),
          hnormGrad] at hholder
        have hbase := (integral_mono_ae hfluxI hnormI (.of_forall fun x => real_inner_le_norm _ _)).trans
          ((le_abs_self _).trans hholder)
        exact hbase.trans (mul_le_mul_of_nonneg_left hpower
          (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))
      have hscalar : |∫ x, G₀ x * v.val.fst x ∂m| ≤ MG * W * a ^ (1 / 3 : ℝ) :=
        section5_linfty_plane_level_set_holder m A hA hAfin G₀ v.val.fst hG2 hVq hsupp
      have henergy : X ^ 2 ≤ (MF * V ^ (1 / 6 : ℝ) + (S : ℝ) * MG) * a ^ (1 / 3 : ℝ) * X := by
        have hbound : MG * W * a ^ (1 / 3 : ℝ) ≤ MG * ((S : ℝ) * X) * a ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWX ENNReal.toReal_nonneg) hroot
        have hnegative : -(∫ x, G₀ x * v.val.fst x ∂m) ≤ MG * W * a ^ (1 / 3 : ℝ) :=
          (neg_le_abs _).trans hscalar
        nlinarith only [hv.2.2.2, hflux, hnegative, hbound]
      have hCoeff : 0 ≤ MF * V ^ (1 / 6 : ℝ) + (S : ℝ) * MG :=
        add_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg)
      have hX : X ≤ (MF * V ^ (1 / 6 : ℝ) + (S : ℝ) * MG) * a ^ (1 / 3 : ℝ) := by
        by_cases hx : X = 0
        · rw [hx]
          exact mul_nonneg hCoeff hroot
        · exact le_of_mul_le_mul_right (by simpa only [pow_two] using henergy)
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
      have hW : W ≤ (S : ℝ) * (MF * V ^ (1 / 6 : ℝ) + (S : ℝ) * MG) * a ^ (1 / 3 : ℝ) :=
        hWX.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hX S.coe_nonneg)
      refine ⟨(memLp_congr_ae hv.2.1).mp hVq, ?_⟩
      have heq := eLpNorm_congr_ae (μ := m) (p := (6 : ℝ≥0∞)) hv.2.1
      rw [← heq]
      exact hW

end PaperFormalization.Internal

end
