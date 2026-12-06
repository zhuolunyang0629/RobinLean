module

public import PaperFormalization.Internal.Section5LinftyBoundLineEnergy
import PaperFormalization.Internal.Section5ReducedUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The one-dimensional energy bound with L1 scalar forcing -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section5_linfty_line_gradient_lower
    (R ε : ℝ) (hε : 0 < ε)
    (g : Lp (E 1) 2 (volume.restrict (Metric.ball (0 : E 1) R))) :
    ε * ‖g‖ ^ 2 ≤ ∫ x, inner ℝ ((ε + ‖x‖ ^ 2) • g x) (g x)
      ∂volume.restrict (Metric.ball 0 R) := by
  calc
    _ = ∫ x, ε * inner ℝ (g x) (g x) ∂volume.restrict (Metric.ball 0 R) := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ _ := integral_mono ((L2.integrable_inner (𝕜 := ℝ) g g).const_mul ε)
      (section5_reduced_gradient_integrable hε g g) (fun x => by
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg ‖x‖))
          real_inner_self_nonneg)

private theorem section5_linfty_line_flux_bound
    (m : Measure (E 1)) (F : E 1 → E 1) (hF : MemLp F 2 m) (g : Lp (E 1) 2 m) :
    (∫ x, inner ℝ (F x) (g x) ∂m) ≤ (eLpNorm F 2 m).toReal * ‖g‖ := by
  have hid : (∫ x, inner ℝ (F x) (g x) ∂m) = inner ℝ (hF.toLp F) g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  rw [hid, ← Lp.norm_toLp F hF]
  exact real_inner_le_norm _ _

private theorem section5_linfty_line_energy_arithmetic
    (ε c NF NG q A M f g : ℝ) (hε : 0 < ε) (hc : 0 ≤ c) (hNF : 0 ≤ NF)
    (hNG : 0 ≤ NG) (hq : 0 ≤ q) (hid : A + M = f - g)
    (hA : ε * q ^ 2 ≤ A) (hM : 0 ≤ M) (hf : f ≤ NF * q)
    (hg : |g| ≤ (c * q) * NG) : q ≤ ε⁻¹ * (NF + c * NG) := by
  have hs : -g ≤ (c * q) * NG := (neg_le_abs g).trans hg
  have he : ε * q ^ 2 ≤ (NF + c * NG) * q := by
    nlinarith only [hid, hA, hM, hf, hs]
  by_cases hz : q = 0
  · rw [hz]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (add_nonneg hNF (mul_nonneg hc hNG))
  · have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    apply (le_inv_mul_iff₀ hε).mpr
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [he]

/-- Energy testing gives the one-dimensional bound for L2 flux and L1 scalar data. -/
theorem section5_linfty_line_energy_norm_bound
    (R ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    let B : O 1 := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let m := volume.restrict (Metric.ball (0 : E 1) R)
    let c := ((m Set.univ) ^ (1 / 2 : ℝ)).toReal
    ∀ (u : ↥(Sobolev.h1_subspace B)) (F : E 1 → E 1) (G : E 1 → ℝ),
      MemLp F 2 m → Integrable G m →
      section5_mem_h10 B u →
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
      eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal
        (ε⁻¹ * c * ((eLpNorm F 2 m).toReal + c * (eLpNorm G 1 m).toReal)) := by
  intro B m c u F G hF hG hu0 hu
  have : IsFiniteMeasure (volume.restrict (B : Set (E 1))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := section5_linfty_line_h10_energy_identity R ε γ hε hγ u F G hF hG hu u hu0
  have he := section5_linfty_line_gradient_lower R ε hε u.val.snd
  have hm : 0 ≤ (2 * γ⁻¹) * ∫ x, u.val.fst x * u.val.fst x ∂m :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => mul_self_nonneg _)
  have hflux := section5_linfty_line_flux_bound m F hF u.val.snd
  have hscalar := section5_linfty_h10_line_pair_bound B G hG u hu0
  have hq := section5_linfty_line_energy_arithmetic ε c (eLpNorm F 2 m).toReal
    (eLpNorm G 1 m).toReal ‖u.val.snd‖ _ _ _ _ hε ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (norm_nonneg _) hi he hm hflux hscalar
  rw [eLpNorm_exponent_top (f := u.val.fst) (μ := m) (Lp.aestronglyMeasurable u.val.fst)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [section5_linfty_h10_line_ae_bound B u hu0] with x hx
  calc
    ‖u.val.fst x‖ ≤ c * ‖u.val.snd‖ := hx
    _ ≤ c * (ε⁻¹ * ((eLpNorm F 2 m).toReal + c * (eLpNorm G 1 m).toReal)) :=
      mul_le_mul_of_nonneg_left hq ENNReal.toReal_nonneg
    _ = _ := by ring

/-- The line energy estimate expressed in normalized forcing norms. -/
theorem section5_linfty_line_normalized_norm_bound
    (R ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    let B : O 1 := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let m := volume.restrict (Metric.ball (0 : E 1) R)
    let c := ((m Set.univ) ^ (1 / 2 : ℝ)).toReal
    ∀ (u : ↥(Sobolev.h1_subspace B)) (F : E 1 → E 1) (G : E 1 → ℝ),
      MemLp (fun x => ε⁻¹ • F x) 2 m →
      MemLp (fun x => ε⁻¹ * G x) 1 m →
      section5_mem_h10 B u →
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
      eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal
        (c * ((eLpNorm (fun x => ε⁻¹ • F x) 2 m).toReal +
          c * (eLpNorm (fun x => ε⁻¹ * G x) 1 m).toReal)) := by
  intro B m c u F G hFn hGn hu0 hu
  have hF : MemLp F 2 m := by
    simpa only [Pi.smul_def, smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using hFn.const_smul ε
  have hG : MemLp G 1 m := by
    simpa only [Pi.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] using hGn.const_smul ε
  have hFN : (eLpNorm (fun x => ε⁻¹ • F x) 2 m).toReal =
      ε⁻¹ * (eLpNorm F 2 m).toReal := by
    change (eLpNorm (ε⁻¹ • F) 2 m).toReal = _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hε.le),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)]
  have hGN : (eLpNorm (fun x => ε⁻¹ * G x) 1 m).toReal =
      ε⁻¹ * (eLpNorm G 1 m).toReal := by
    change (eLpNorm (ε⁻¹ • G) 1 m).toReal = _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hε.le),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)]
  have hb := section5_linfty_line_energy_norm_bound R ε γ hε hγ u F G hF
    (memLp_one_iff_integrable.mp hG) hu0 hu
  rw [hFN, hGN]
  convert hb using 1
  congr 1
  ring

end PaperFormalization.Internal

end
