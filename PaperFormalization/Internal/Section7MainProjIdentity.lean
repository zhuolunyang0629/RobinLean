module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section7MainProjRadial1D
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjCartesianInt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 1: the first-mode very weak identity

Polar coordinates (`section7_proj_integrable_polar`) applied to the Cartesian step
(`t7_proj_cartesian_statement`), the sphere first modes (`Section7MainProjSphere`) and the
one-dimensional identity `(ρψ′)′ − ρcψ = r^{n−1} m(r²)` give `t7_proj_identity_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The the first-mode projection identity from the Cartesian step. -/
theorem section7_proj_identity_of_cartesian (hcart : t7_proj_cartesian_statement) :
    t7_proj_identity_statement := by
  intro n hn ε γ hε hγ vb F G V M hred hV hVc hFm hGm hbd ψ hψ hψc hψs
  have hcartI := hcart n hn ε γ hε hγ vb F G V hred hV ψ hψ hψc hψs
  have hd : 1 ≤ n - 1 := by omega
  have hdd : n - 1 - 1 = n - 2 := by omega
  have hωpos := section7_proj_sphere_real_pos (n - 1) hd
  obtain ⟨δ, hδ, hδ2, hψ0⟩ := section7_proj_support_gap ψ hψc hψs
  have hη : ContDiff ℝ ∞ (section7_proj_eta ψ) := section7_proj_eta_contDiff ψ hψ δ hδ hδ2 hψ0
  have hη0 := section7_proj_eta_zero ψ δ hδ hδ2 hψ0
  have hψη : ∀ r, 0 < r → ψ r = r * section7_proj_eta ψ (r ^ 2) := fun r hr => by
    rw [section7_proj_eta_sq ψ r hr]
    field_simp
  have hdψ := fun r (hr : 0 < r) => section7_proj_deriv_psi ψ _ hη hψη r hr
  have hrad := fun r (hr : 0 < r) => section7_proj_radial_identity n hn ε γ hε ψ _ hη hψη r hr
  generalize section7_proj_eta ψ = η at hη hη0 hψη hdψ hrad hcartI
  have hq : (1 - δ) ^ 2 < 1 := by nlinarith
  have hη1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hη2 : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη1).2
  have hη10 := section7_proj_deriv_zero η _ _ hη0
  have hη20 := section7_proj_deriv_zero (deriv η) _ _ hη10
  have hηD : Differentiable ℝ η := hη.differentiable (by simp)
  have hcoord := section7_proj_coord_contDiff (t7j1 n hn)
  have hmC : ContDiff ℝ ∞ (section7_proj_m n ε γ η) := by
    have e : section7_proj_m n ε γ η = fun s => 4 * s * deriv η s + 2 * η s +
        (ε + s) * ((2 * (n : ℝ) + 2) * deriv η s + 4 * s * deriv (deriv η) s) -
          (2 / γ) * η s := rfl
    rw [e]
    exact ((((contDiff_const.mul contDiff_id).mul hη1).add (contDiff_const.mul hη)).add
      ((contDiff_const.add contDiff_id).mul ((contDiff_const.mul hη1).add
        ((contDiff_const.mul contDiff_id).mul hη2)))).sub (contDiff_const.mul hη)
  have hm0 : ∀ s, (s < δ ^ 2 ∨ (1 - δ) ^ 2 < s) → section7_proj_m n ε γ η s = 0 := fun s hs => by
    simp [section7_proj_m, hη0 s hs, hη10 s hs, hη20 s hs]
  obtain ⟨hhs, hhc, hht, hKB⟩ := section7_proj_radial_test (section7_proj_m n ε γ η) hmC _ _ hq
    hm0 (fun x => x (t7j1 n hn)) hcoord
  obtain ⟨hΦs, hΦc, hΦt, -⟩ :=
    section7_proj_radial_test η hη _ _ hq hη0 (fun x => x (t7j1 n hn)) hcoord
  have hΦB := hΦt.trans hKB
  -- the `V` side
  have hLint : Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      V t * (t (t7j1 n hn) * section7_proj_m n ε γ η (‖t‖ ^ 2))) := by
    have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        V t * (section7_proj_m n ε γ η (‖t‖ ^ 2) * t (t7j1 n hn))) :=
      ContinuousOn.continuous_of_tsupport_subset (hVc.mul hhs.continuous.continuousOn)
        Metric.isOpen_ball (tsupport_mul_subset_right.trans (hht.trans hKB))
    have hcs : HasCompactSupport (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        V t * (section7_proj_m n ε γ η (‖t‖ ^ 2) * t (t7j1 n hn))) := hhc.mul_left
    refine (hcont.integrable_of_hasCompactSupport hcs).congr (Eventually.of_forall (fun t => ?_))
    show V t * (section7_proj_m n ε γ η (‖t‖ ^ 2) * t (t7j1 n hn)) =
      V t * (t (t7j1 n hn) * section7_proj_m n ε γ η (‖t‖ ^ 2))
    ring
  have hLz : ∀ x : EuclideanSpace ℝ (Fin (n - 1)), 1 ≤ ‖x‖ →
      V x * (x (t7j1 n hn) * section7_proj_m n ε γ η (‖x‖ ^ 2)) = 0 := by
    intro x hx
    have h2 : (1 - δ) ^ 2 < ‖x‖ ^ 2 := by nlinarith
    rw [hm0 _ (Or.inr h2)]
    ring
  have hL := section7_proj_integrable_polar (n - 1) hd 1 _ hLint hLz
  -- the forcing side
  obtain ⟨-, -, hred3⟩ := hred
  obtain ⟨-, i2, -, i4, -⟩ := hred3 _ hΦs hΦc hΦB
  have hDΦz : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn)) x = 0 :=
    fun x hx => fderiv_of_notMem_tsupport ℝ (fun h => hx (hΦB h))
  have hΦz : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      η (‖x‖ ^ 2) * x (t7j1 n hn) = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (f := fun x : EuclideanSpace ℝ (Fin (n - 1)) =>
      η (‖x‖ ^ 2) * x (t7j1 n hn)) (fun h => hx (hΦB h))
  have i2f : Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      -(fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn)) t (F t))) :=
    (IntegrableOn.integrable_of_forall_notMem_eq_zero i2 (fun x hx => by
      rw [hDΦz x hx, ContinuousLinearMap.zero_apply])).neg
  have i4f : Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      G t * (η (‖t‖ ^ 2) * t (t7j1 n hn))) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero i4 (fun x hx => by rw [hΦz x hx, mul_zero])
  have hRint : Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      -(fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn)) t (F t)) +
        G t * (η (‖t‖ ^ 2) * t (t7j1 n hn))) := i2f.add i4f
  have hRz : ∀ x : EuclideanSpace ℝ (Fin (n - 1)), 1 ≤ ‖x‖ →
      -(fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn)) x (F x)) +
        G x * (η (‖x‖ ^ 2) * x (t7j1 n hn)) = 0 := by
    intro x hx
    have hxB : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
      rw [mem_ball_zero_iff, not_lt]
      exact hx
    rw [hDΦz x hxB, hΦz x hxB, ContinuousLinearMap.zero_apply, mul_zero, neg_zero, add_zero]
  have hR := section7_proj_integrable_polar (n - 1) hd 1 _ hRint hRz
  have hcartI' : (∫ t, V t * (t (t7j1 n hn) * section7_proj_m n ε γ η (‖t‖ ^ 2))) =
      ∫ t, (-(fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n - 1)) => η (‖x‖ ^ 2) * x (t7j1 n hn))
        t (F t)) + G t * (η (‖t‖ ^ 2) * t (t7j1 n hn))) := by
    rw [integral_add i2f i4f, integral_neg]
    exact hcartI
  rw [hL, hR] at hcartI'
  have hfinal := mul_left_cancel₀ hωpos.ne' hcartI'
  refine Eq.trans ?_ (hfinal.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [section7_proj_sphere_L n hn hd _ V r hr.1, hrad r hr.1]
    have hp : r ^ (n - 1) = r ^ (n - 1 - 1) * r := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [section7_proj_sphere_R n hn hd η hηD F G hFm hGm M hbd r hr, hdψ r hr.1, hψη r hr.1, hdd]
    have hr0 : r ≠ 0 := hr.1.ne'
    field_simp
    ring

/-- The first-mode projection part 1 (the first-mode very weak identity). -/
theorem section7_proj_identity : t7_proj_identity_statement :=
  section7_proj_identity_of_cartesian section7_proj_cartesian

end PaperFormalization.Internal

end
