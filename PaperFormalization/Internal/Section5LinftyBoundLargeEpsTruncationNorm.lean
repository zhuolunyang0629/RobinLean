module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsEnergy
public import PaperFormalization.Internal.Section5LinftyBoundH10Sobolev
import PaperFormalization.Internal.Section5LinftyBoundLevelSetHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.3 for `ε ≥ 1`: truncation norm from source data in dimensions at least three -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The large-ε truncation estimate with its square-root superlevel measure factor.
All analytic inputs are derived from the source hypotheses in this theorem. -/
theorem section5_linfty_i02_truncation_norm
    (d : ℕ) (hd : 3 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : 1 ≤ ε) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤)
    (k : ℝ) (hk : 0 ≤ k) :
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let q : ℝ≥0 := 2 * d / (d - 2)
    let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
    let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
    let MG := (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal
    MemLp (fun x => max (u.val.fst x - k) 0) (q : ℝ≥0∞) m ∧
    (eLpNorm (fun x => max (u.val.fst x - k) 0) q m).toReal ≤
      (S : ℝ) * (MF + (S : ℝ) * MG) * (m.real {x | k < u.val.fst x}) ^ (1 / 2 : ℝ) := by
  classical
  intro m q S MF MG
  let A := {x : E d | k < u.val.fst x}
  let a := (m.real A) ^ (1 / 2 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Lp.stronglyMeasurable u.val.fst).measurable
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hAfin : m A < ⊤ := measure_lt_top m A
  let F₀ := fun x => ε⁻¹ • F x
  let G₀ := fun x => ε⁻¹ * G x
  have hFT := (section5_linfty_i02_forcing_memLp_top d (by omega) ε σ s
    hε hε1 hσ hs F hu.1 hF).1
  have hGD := section5_linfty_i02_scalar_memLp_dimension d (by omega) ε σ s
    hε hε1 hσ hs G hu.2.1 hG
  have hdata := section5_linfty_i02_data_memLp_two d (by omega) ε γ σ s
    hε hε1 hγ hσ hs u F G hu hF hG
  have hF2 : MemLp F₀ 2 m := hdata.1.const_smul ε⁻¹
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd2 : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hqinv : (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    dsimp only [q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    field_simp
  have hqpos : (0 : ℝ) < q := by
    dsimp only [q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    positivity
  have : ENNReal.HolderTriple (d : ℝ≥0∞) (q : ℝ≥0∞) 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by
      simp only [ENNReal.toReal_natCast, ENNReal.coe_toReal, ENNReal.toReal_ofNat]
      rw [hqinv]
      ring, by simpa only [ENNReal.toReal_natCast] using (lt_trans (by norm_num : (0 : ℝ) < 2) hdR),
      by simpa only [ENNReal.coe_toReal] using hqpos⟩
  exact (section5_linfty_i02_truncation_energy d (by omega) ε γ σ s hε hε1 hγ hσ hs
    u F G hu0 hu hF hG k hk).elim fun v hv => by
    let X := ‖v.val.snd‖
    let W := (eLpNorm v.val.fst q m).toReal
    have hSob : eLpNorm v.val.fst q m ≤ (S : ℝ≥0∞) * eLpNorm v.val.snd 2 m := by
      simpa only [q, S, m, TopologicalSpace.Opens.coe_mk] using
        section5_linfty_h10_sobolev d hd ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v hv.1
    have hVq : MemLp v.val.fst (q : ℝ≥0∞) m :=
      lt_of_le_of_lt hSob (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top _))
    have hnormGrad : (eLpNorm v.val.snd 2 m).toReal = X := by
      simpa only [X, m, TopologicalSpace.Opens.coe_mk] using (Lp.norm_def v.val.snd).symm
    have hWX : W ≤ (S : ℝ) * X := by
      have hfinit : (S : ℝ≥0∞) * eLpNorm v.val.snd 2 m ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top
          (show eLpNorm v.val.snd 2 m ≠ ⊤ from Lp.eLpNorm_ne_top _)
      have h : (eLpNorm v.val.fst q m).toReal ≤
          ((S : ℝ≥0∞) * eLpNorm v.val.snd 2 m).toReal :=
        ENNReal.toReal_mono hfinit hSob
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hnormGrad] at h
      exact h
    have hsupp : ∀ᵐ x ∂m, x ∉ A → v.val.fst x = 0 := by
      filter_upwards [hv.2.1] with x hx hmem
      rw [hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hmem))]
    have hgsupp : ∀ᵐ x ∂m, x ∉ A → ‖v.val.snd x‖ = 0 := by
      filter_upwards [hv.2.2.1] with x hx hmem
      rw [hx, ite_eq_right (show ¬ k < u.val.fst x from hmem), norm_zero]
    have hflux : (∫ x, inner ℝ (F₀ x) (v.val.snd x) ∂m) ≤ MF * X * a := by
      have hfluxI : Integrable (fun x => inner ℝ (F₀ x) (v.val.snd x)) m :=
        (L2.integrable_inner (𝕜 := ℝ) (hF2.toLp F₀) v.val.snd).congr (by
          filter_upwards [hF2.coeFn_toLp] with x hx
          rw [hx])
      have hnormI := hF2.norm.integrable_mul (Lp.memLp v.val.snd).norm
      have hholder := section5_linfty_level_set_holder m A hA hAfin ∞ 2
        (fun x => ‖F₀ x‖) (fun x => ‖v.val.snd x‖) hFT.norm (Lp.memLp v.val.snd).norm hgsupp
      rw [eLpNorm_norm F₀ hF2.aestronglyMeasurable,
        eLpNorm_norm (μ := m) (p := (2 : ℝ≥0∞)) v.val.snd
          (show AEStronglyMeasurable (v.val.snd : E d → E d) m from Lp.aestronglyMeasurable _),
        hnormGrad] at hholder
      exact (integral_mono_ae hfluxI hnormI (.of_forall fun x => real_inner_le_norm _ _)).trans
        ((le_abs_self _).trans hholder)
    have hscalar : |∫ x, G₀ x * v.val.fst x ∂m| ≤ MG * W * a :=
      section5_linfty_level_set_holder m A hA hAfin (d : ℝ≥0∞) q G₀ v.val.fst hGD hVq hsupp
    have henergy : X ^ 2 ≤ (MF + (S : ℝ) * MG) * a * X := by
      have hbound : MG * W * a ≤ MG * ((S : ℝ) * X) * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWX ENNReal.toReal_nonneg) ha
      have hnegative : -(∫ x, G₀ x * v.val.fst x ∂m) ≤ MG * W * a :=
        (neg_le_abs _).trans hscalar
      nlinarith only [hv.2.2.2, hflux, hnegative, hbound]
    have hX : X ≤ (MF + (S : ℝ) * MG) * a := by
      by_cases hx : X = 0
      · rw [hx]
        exact mul_nonneg (add_nonneg ENNReal.toReal_nonneg
          (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg)) ha
      · have hxpos : 0 < X := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
        exact le_of_mul_le_mul_right (by simpa only [pow_two] using henergy) hxpos
    have hW : W ≤ (S : ℝ) * (MF + (S : ℝ) * MG) * a :=
      hWX.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hX S.coe_nonneg)
    refine ⟨(memLp_congr_ae hv.2.1).mp hVq, ?_⟩
    have heq := eLpNorm_congr_ae (μ := m) (p := (q : ℝ≥0∞)) hv.2.1
    rw [← heq]
    exact hW

end PaperFormalization.Internal

end
