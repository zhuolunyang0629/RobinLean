module

public import PaperFormalization.Internal.Section5LinftyBoundH10SobolevLine
import PaperFormalization.Internal.Section5H10Linear
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # L1 scalar forcing on the literal one-dimensional H10 space -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The interval endpoint as an almost-everywhere real bound. -/
theorem section5_linfty_h10_line_ae_bound
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))]
    (u : ↥(Sobolev.h1_subspace B)) (hu : section5_mem_h10 B u) :
    ∀ᵐ x ∂volume.restrict (B : Set (E 1)), ‖u.val.fst x‖ ≤
      (((volume.restrict (B : Set (E 1))) Set.univ) ^ (1 / 2 : ℝ)).toReal * ‖u.val.snd‖ := by
  let m := volume.restrict (B : Set (E 1))
  let c := (m Set.univ) ^ (1 / 2 : ℝ)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top m _)
  have hb := section5_linfty_h10_sobolev_line B u hu
  have ht : c * eLpNorm u.val.snd 2 m ≠ ⊤ := ENNReal.mul_ne_top hc (Lp.eLpNorm_ne_top _)
  have ha : ∀ᵐ x ∂m, ‖u.val.fst x‖ₑ ≤ c * eLpNorm u.val.snd 2 m := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u.val.fst)] at hb
    exact (ae_le_eLpNormEssSup (f := u.val.fst)).mono fun x hx => hx.trans hb
  filter_upwards [ha] with x hx
  have hr := ENNReal.toReal_mono ht hx
  rw [ENNReal.toReal_mul] at hr
  rw [← Lp.norm_def u.val.snd] at hr
  simpa only [toReal_enorm] using hr

private theorem section5_linfty_line_integral_mul_bound
    {α : Type*} [MeasurableSpace α] (m : Measure α) (G f : α → ℝ) (b : ℝ)
    (hG : Integrable G m) (hf : ∀ᵐ x ∂m, ‖f x‖ ≤ b) :
    ‖∫ x, G x * f x ∂m‖ ≤ b * (∫ x, ‖G x‖ ∂m) := by
  calc
    _ ≤ ∫ x, b * ‖G x‖ ∂m := by
      apply norm_integral_le_of_norm_le (hG.norm.const_mul b)
      filter_upwards [hf] with x hx
      calc
        ‖G x * f x‖ = ‖G x‖ * ‖f x‖ := norm_mul _ _
        _ ≤ ‖G x‖ * b := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = b * ‖G x‖ := mul_comm _ _
    _ = _ := integral_const_mul b _

/-- L1 scalar forcing is bounded on the actual line H10 space. -/
theorem section5_linfty_h10_line_pair_bound
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))]
    (G : E 1 → ℝ) (hG : Integrable G (volume.restrict (B : Set (E 1))))
    (u : ↥(Sobolev.h1_subspace B)) (hu : section5_mem_h10 B u) :
    ‖∫ x, G x * u.val.fst x ∂volume.restrict (B : Set (E 1))‖ ≤
      ((((volume.restrict (B : Set (E 1))) Set.univ) ^ (1 / 2 : ℝ)).toReal * ‖u.val.snd‖) *
      (eLpNorm G 1 (volume.restrict (B : Set (E 1)))).toReal := by
  have hb := section5_linfty_line_integral_mul_bound _ G u.val.fst _ hG
    (section5_linfty_h10_line_ae_bound B u hu)
  rw [integral_norm_eq_lintegral_enorm hG.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable] at hb
  exact hb

private theorem section5_linfty_line_pair_integrable
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))]
    (G : E 1 → ℝ) (hG : Integrable G (volume.restrict (B : Set (E 1))))
    (u : ↥(Sobolev.h1_subspace B)) (hu : section5_mem_h10 B u) :
    Integrable (fun x => G x * u.val.fst x) (volume.restrict (B : Set (E 1))) := by
  have hb := section5_linfty_h10_line_ae_bound B u hu
  exact hG.mul_of_top_left (memLp_top_of_bound (Lp.aestronglyMeasurable _) _ hb)

private theorem section5_linfty_line_exists_h10_submodule (B : O 1) :
    ∃ p : Submodule ℝ ↥(Sobolev.h1_subspace B),
      ∀ z, z ∈ p ↔ section5_mem_h10 B z := by
  let H := ↥(Sobolev.h1_subspace B)
  have hz : section5_mem_h10 B (0 : H) := by
    apply subset_closure
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_, ?_⟩
    · simp only [tsupport_zero, Set.empty_subset]
    · exact (Lp.coeFn_zero ℝ 2 (volume.restrict (B : Set (E 1)))).symm
  let p : Submodule ℝ H :=
    { carrier := {z | section5_mem_h10 B z}
      zero_mem' := hz
      add_mem' := fun hu hv => by
        simpa only [Set.mem_ofPred_eq, one_smul] using section5_h10_linear 1 B _ _ 1 1 hu hv
      smul_mem' := fun a z hu => by
        simpa only [Set.mem_ofPred_eq, zero_smul, add_zero] using section5_h10_linear 1 B z 0 a 0 hu hz }
  exact ⟨p, fun _ => Iff.rfl⟩

private theorem section5_linfty_line_pair_add
    {α : Type*} [MeasurableSpace α] (m : Measure α) (G : α → ℝ)
    (f g : Lp ℝ 2 m)
    (hf : Integrable (fun x => G x * f x) m)
    (hg : Integrable (fun x => G x * g x) m) :
    (∫ x, G x * (f + g) x ∂m) = (∫ x, G x * f x ∂m) + (∫ x, G x * g x ∂m) := by
  have he : (fun x => G x * (f + g) x) =ᵐ[m] (fun x => G x * f x + G x * g x) := by
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [Pi.add_apply] at hx
    exact (congrArg (fun r : ℝ => G x * r) hx).trans (mul_add _ _ _)
  rw [integral_congr_ae he, integral_add hf hg]

private theorem section5_linfty_line_pair_smul
    {α : Type*} [MeasurableSpace α] (m : Measure α) (G : α → ℝ)
    (f : Lp ℝ 2 m) (a : ℝ) :
    (∫ x, G x * (a • f) x ∂m) = a * (∫ x, G x * f x ∂m) := by
  have he : (fun x => G x * (a • f) x) =ᵐ[m] (fun x => a * (G x * f x)) := by
    filter_upwards [Lp.coeFn_smul a f] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    calc
      _ = G x * (a * f x) := congrArg (fun r : ℝ => G x * r) hx
      _ = _ := by ring
  rw [integral_congr_ae he, integral_const_mul]

/-- L1 forcing acts continuously on the literal H10 subspace and extends to H1. -/
theorem section5_linfty_line_exists_scalar_form
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))]
    (G : E 1 → ℝ) (hG : Integrable G (volume.restrict (B : Set (E 1)))) :
    ∃ L : ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ, ∀ z,
      section5_mem_h10 B z → L z = ∫ x, G x * z.val.fst x ∂volume.restrict (B : Set (E 1)) := by
  let m := volume.restrict (B : Set (E 1))
  exact (section5_linfty_line_exists_h10_submodule B).elim fun p hp => by
    have hi (z : p) : Integrable (fun x => G x * z.val.val.fst x) m :=
      section5_linfty_line_pair_integrable B G hG z.val ((hp z.val).mp z.property)
    let l : p →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∫ x, G x * z.val.val.fst x ∂m
        map_add' := fun z w => section5_linfty_line_pair_add m G
          z.val.val.fst w.val.val.fst (hi z) (hi w)
        map_smul' := fun a z => section5_linfty_line_pair_smul m G z.val.val.fst a }
    let c := ((m Set.univ) ^ (1 / 2 : ℝ)).toReal
    let N := (eLpNorm G 1 m).toReal
    have hb (z : p) : ‖l z‖ ≤ (c * N) * ‖z‖ := by
      have hle := section5_linfty_h10_line_pair_bound B G hG z.val ((hp z.val).mp z.property)
      change ‖∫ x, G x * z.val.val.fst x ∂m‖ ≤ _
      calc
        _ ≤ (c * ‖z.val.val.snd‖) * N := hle
        _ = (c * N) * ‖z.val.val.snd‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val.val)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact (exists_extension_norm_eq p (l.mkContinuous _ hb)).elim fun L hL =>
      ⟨L, fun z hz => hL.1 ⟨z, (hp z).mpr hz⟩⟩

end PaperFormalization.Internal

end
