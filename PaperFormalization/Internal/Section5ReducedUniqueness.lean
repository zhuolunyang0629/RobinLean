module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Reduced H¹₀ uniqueness and its continuous energy pairing

The positive zeroth-order term gives coercivity in the full frozen H¹ norm.
The homogeneous weak equation annihilates the compact smooth family defining
H¹₀, hence its closure. This includes dimension zero and uses no Poincaré estimate.
-/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Bounded scalar multiplication on the actual vector L² space. -/
theorem section5_exists_bounded_multiplier {d : ℕ} {μ : Measure (E d)}
    (a : E d → ℝ) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hC : ∀ᵐ t ∂μ, |a t| ≤ C) :
    ∃ T : Lp (E d) 2 μ →L[ℝ] Lp (E d) 2 μ,
      ∀ f, (T f : E d → E d) =ᵐ[μ] fun t => a t • f t := by
  have hm (f : Lp (E d) 2 μ) : MemLp (fun t => a t • f t) 2 μ := by
    apply (Lp.memLp f).of_le_mul (c := C) (ha.smul (Lp.aestronglyMeasurable f))
    filter_upwards [hC] with t ht
    change ‖a t • f t‖ ≤ C * ‖f t‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  let T₀ : Lp (E d) 2 μ →ₗ[ℝ] Lp (E d) 2 μ :=
    { toFun := fun f => (hm f).toLp (fun t => a t • f t)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp,
          (hm g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)] with t hfg hf hg hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hfg, hsum, hf, hg, hadd]
        exact smul_add _ _ _
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [(hm (r • f)).coeFn_toLp, (hm f).coeFn_toLp,
          Lp.coeFn_smul r f, Lp.coeFn_smul r ((hm f).toLp _)] with t hrf hf hr hprod
        simp only [Pi.smul_apply] at hr hprod
        change ((hm (r • f)).toLp _) t = (r • ((hm f).toLp _)) t
        rw [hrf, hprod, hf, hr]
        exact smul_comm _ _ _ }
  refine ⟨T₀.mkContinuous C ?_, fun f => (hm f).coeFn_toLp⟩
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hm f).coeFn_toLp, hC] with t ht hCt
  change ‖((hm f).toLp (fun t => a t • f t)) t‖ ≤ C * ‖f t‖
  rw [ht, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hCt (norm_nonneg _)

/-- The coefficient of the reduced equation is bounded on its ball. -/
theorem section5_reduced_weight_bound {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (t : E d) (ht : t ∈ Metric.ball 0 R) :
    |ε + ‖t‖ ^ 2| ≤ ε + R ^ 2 := by
  have ht' : ‖t‖ < R := by simpa using ht
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ht'.le 2)

/-- L² stability of the positive coefficient on a ball. -/
theorem section5_reduced_weight_memLp {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (f : Lp (E d) 2 (volume.restrict (Metric.ball (0 : E d) R))) :
    MemLp (fun t => (ε + ‖t‖ ^ 2) • f t) 2
      (volume.restrict (Metric.ball (0 : E d) R)) := by
  apply (Lp.memLp f).of_le_mul (c := ε + R ^ 2)
    ((show Continuous (fun t : E d => ε + ‖t‖ ^ 2) by fun_prop).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f))
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
  change ‖(ε + ‖t‖ ^ 2) • f t‖ ≤ (ε + R ^ 2) * ‖f t‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (section5_reduced_weight_bound hε t ht) (norm_nonneg _)

/-- The weighted gradient pairing is genuinely integrable. -/
theorem section5_reduced_gradient_integrable {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (f g : Lp (E d) 2 (volume.restrict (Metric.ball (0 : E d) R))) :
    Integrable (fun t => inner ℝ ((ε + ‖t‖ ^ 2) • f t) (g t))
      (volume.restrict (Metric.ball (0 : E d) R)) := by
  let hf := section5_reduced_weight_memLp hε f
  exact (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) g).congr
    (by
      filter_upwards [hf.coeFn_toLp] with t ht
      rw [ht])

/-- A continuous bilinear realization of the literal reduced energy. -/
theorem section5_exists_reduced_energy_form (d : ℕ) (R ε γ : ℝ) (hε : 0 < ε) :
    let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∃ A : ↥(Sobolev.h1_subspace B) →L[ℝ] ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ,
      ∀ u v, A u v =
        (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
          ∂volume.restrict (Metric.ball 0 R)) +
        (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst := by
  intro B
  let μ := volume.restrict (Metric.ball (0 : E d) R)
  let H := ↥(Sobolev.h1_subspace B)
  let P : H →L[ℝ] Lp ℝ 2 μ :=
    (WithLp.fstL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  let D : H →L[ℝ] Lp (E d) 2 μ :=
    (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  have hb : ∀ᵐ t ∂μ, |ε + ‖t‖ ^ 2| ≤ ε + R ^ 2 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
    exact section5_reduced_weight_bound hε t ht
  exact (section5_exists_bounded_multiplier (fun t : E d => ε + ‖t‖ ^ 2)
    (by fun_prop) (ε + R ^ 2) hb).elim fun T hT => by
    refine ⟨(innerSL ℝ).bilinearComp (T.comp D) D +
      (2 * γ⁻¹) • (innerSL ℝ).bilinearComp P P, ?_⟩
    intro u v
    change inner ℝ (T (D u)) (D v) + (2 * γ⁻¹) * inner ℝ (P u) (P v) = _
    rw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hT (D u)] with t ht
    exact congrArg (fun x : E d => inner ℝ x (D v t)) ht

/-- The reduced energy controls the full frozen H¹ norm. -/
theorem section5_reduced_energy_coercive (d : ℕ) (R ε γ : ℝ) (hε : 0 < ε)
    (hγ : 0 < γ)
    (A : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (hA : ∀ u v, A u v =
      (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
      (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ A u u := by
  refine ⟨min ε (2 * γ⁻¹), lt_min hε (by positivity), ?_⟩
  intro u
  have hgrad : ε * ‖u.val.snd‖ ^ 2 ≤
      ∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (u.val.snd t)
        ∂volume.restrict (Metric.ball 0 R) := by
    calc
      ε * ‖u.val.snd‖ ^ 2 =
          ∫ t, ε * inner ℝ (u.val.snd t) (u.val.snd t)
            ∂volume.restrict (Metric.ball 0 R) := by
        rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
      _ ≤ _ := integral_mono ((L2.integrable_inner (𝕜 := ℝ) u.val.snd u.val.snd).const_mul ε)
        (section5_reduced_gradient_integrable hε u.val.snd u.val.snd) (fun t => by
          rw [real_inner_smul_left]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg ‖t‖))
            real_inner_self_nonneg)
  rw [hA, real_inner_self_eq_norm_sq]
  calc
    min ε (2 * γ⁻¹) * ‖u‖ ^ 2 =
        min ε (2 * γ⁻¹) * ‖u.val.snd‖ ^ 2 +
        min ε (2 * γ⁻¹) * ‖u.val.fst‖ ^ 2 := by
      change min ε (2 * γ⁻¹) * ‖u.val‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      ring
    _ ≤ ε * ‖u.val.snd‖ ^ 2 + (2 * γ⁻¹) * ‖u.val.fst‖ ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := add_le_add hgrad le_rfl

/-- Identification of a smooth test with the continuous H¹ pairing. -/
theorem section5_reduced_energy_test (d : ℕ) (R ε γ : ℝ)
    (A : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩) →L[ℝ] ℝ)
    (hA : ∀ u v, A u v =
      (∫ t, inner ℝ ((ε + ‖t‖ ^ 2) • u.val.snd t) (v.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
      (2 * γ⁻¹) * inner ℝ u.val.fst v.val.fst)
    (u z : ↥(Sobolev.h1_subspace ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hz : ψ =ᵐ[volume.restrict (Metric.ball 0 R)] z.val.fst) :
    A u z =
      (∫ t, (fderiv ℝ ψ t) ((ε + ‖t‖ ^ 2) • u.val.snd t)
        ∂volume.restrict (Metric.ball 0 R)) +
      ∫ t, (2 * γ⁻¹ * u.val.fst t) * ψ t ∂volume.restrict (Metric.ball 0 R) := by
  have hg := ae_eq_gradient_of_h1_representative_of_contDiff z
    (hψ.of_le (by simp)) hz.symm
  rw [hA, L2.inner_def, ← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hg] with t ht
    rw [ht, real_inner_comm, inner_gradient_left]
  · apply integral_congr_ae
    filter_upwards [hz] with t ht
    rw [Real.inner_apply, ← ht]
    ring

end PaperFormalization.Internal

end
