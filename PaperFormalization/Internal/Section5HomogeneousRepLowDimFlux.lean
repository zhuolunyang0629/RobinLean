module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-! # Weak differentiation of the one-dimensional homogeneous flux.

The raw test calculation is separated from the frozen-carrier wrapper;
the wrapper derives every raw premise from the actual H¹ pair and reduced equation. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_linear_apply (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin 1)) (a : ℝ) :
    L v * (a * section5_a01_line.symm w) =
      section5_a01_line.symm v * L (a • w) := by
  let j := section5_a01_line
  have heq (z : EuclideanSpace ℝ (Fin 1)) : z = j.symm z • j 1 := by
    rw [← map_smul j, smul_eq_mul, mul_one, j.apply_symm_apply]
  conv_lhs => rw [heq v]
  conv_rhs => arg 2; rw [heq w]
  simp only [map_smul, smul_eq_mul]
  ring

theorem section5_a01_weak_gradient_flux
    (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {a : EuclideanSpace ℝ (Fin 1) → ℝ} {m : ℝ}
    (hf : LocallyIntegrableOn f B volume) (hw : LocallyIntegrableOn w B volume)
    (ha : Continuous a)
    (hweak : ∀ φ : TestFunction B ℝ ⊤,
      (∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))), (fderiv ℝ φ x) (a x • w x)) +
      (∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))), (m * f x) * φ x) = 0) :
    Sobolev.has_weak_gradient_on B
      (fun x => a x * section5_a01_line.symm (w x))
      (fun x => (m * f x) • section5_a01_line 1) := by
  let j := section5_a01_line
  have hg : LocallyIntegrableOn (fun x => j.symm (w x)) B volume :=
    j.symm.toLinearIsometry.toContinuousLinearMap.locallyIntegrableOn_comp hw
  have hml : LocallyIntegrableOn (fun x => m * f x) B volume :=
    hf.continuousOn_mul continuousOn_const B.isOpen.isLocallyClosed
  have hm : LocallyIntegrableOn (fun x => (m * f x) • j 1) B volume :=
    LocallyIntegrableOn.smul_continuousOn B.isOpen.isLocallyClosed hml continuousOn_const
  refine ⟨hg.continuousOn_mul ha.continuousOn B.isOpen.isLocallyClosed, hm, ?_⟩
  intro v φ
  let ψ : TestFunction B ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
  have hPDE := hweak φ
  have hl (x : EuclideanSpace ℝ (Fin 1)) :
      φ x * inner ℝ v ((m * f x) • j 1) =
        j.symm v * ((m * f x) * φ x) := by
    have hi : inner ℝ v (j 1) = j.symm v := by
      simpa only [j.symm_apply_apply, Real.inner_apply, mul_one] using
        (j.symm.inner_map_map v (j 1)).symm
    rw [inner_smul_right, hi]
    ring
  have hr (x : EuclideanSpace ℝ (Fin 1)) :
      ψ x * (a x * j.symm (w x)) =
        j.symm v * ((fderiv ℝ φ x) (a x • w x)) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
    exact section5_a01_linear_apply _ _ _ _
  have hlset : (∫ x, φ x * inner ℝ v ((m * f x) • j 1)) =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))), φ x * inner ℝ v ((m * f x) • j 1) := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x hx
    rw [φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hrset : (∫ x, ψ x * (a x * j.symm (w x))) =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))), ψ x * (a x * j.symm (w x)) := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x hx
    rw [ψ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  change (∫ x, φ x * inner ℝ v ((m * f x) • j 1)) =
    -(∫ x, ψ x * (a x * j.symm (w x)))
  rw [hlset, hrset]
  simp_rw [hl, hr]
  rw [integral_const_mul, integral_const_mul]
  have hsum : (∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))), (m * f x) * φ x) =
      -(∫ x in (B : Set (EuclideanSpace ℝ (Fin 1))),
        (fderiv ℝ φ x) (a x • w x)) := by
    exact eq_neg_of_add_eq_zero_right hPDE
  rw [hsum, mul_neg]

theorem section5_a01_flux_weak_gradient {R ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace
      (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))))
    (hu : Section5.section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0)) :
    Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      (fun x => (ε + ‖x‖ ^ 2) * section5_a01_line.symm (u.val.snd x))
      (fun x => (2 * γ⁻¹ * u.val.fst x) • section5_a01_line 1) := by
  refine section5_a01_weak_gradient_flux ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    (f := fun x => u.val.fst x) (w := fun x => u.val.snd x)
    (a := fun x => ε + ‖x‖ ^ 2) (m := 2 * γ⁻¹)
    u.property.1 u.property.2.1 (continuous_const.add (continuous_norm.pow 2)) ?_
  intro φ
  simpa only [one_mul, sub_zero, add_zero] using
    (hu.2.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset).2.2.2.2


end PaperFormalization.Internal
