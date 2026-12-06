module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainProjCartesian
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section7MainProjWeakIBP
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 1, Cartesian step: the integral identity

`section7_proj_cartesian_core` does the integral bookkeeping for abstract tests (restricted ↔ full integrals,
weak-gradient integration by parts, `v̄ = V` a.e.); `section7_proj_cartesian` proves
`t7_proj_cartesian_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_cartesian_core {d : ℕ} (ε γ : ℝ)
    (Φ χa χb mfun f V G : EuclideanSpace ℝ (Fin d) → ℝ)
    (g F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (e : EuclideanSpace ℝ (Fin d))
    (hfg : Sobolev.has_weak_gradient_on
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g)
    (hV : f =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] V)
    (hΦB : tsupport Φ ⊆ Metric.ball 0 1)
    (hAs : ContDiff ℝ ∞ χa) (hAc : HasCompactSupport χa) (hAB : tsupport χa ⊆ Metric.ball 0 1)
    (hBs : ContDiff ℝ ∞ χb) (hBc : HasCompactSupport χb) (hBB : tsupport χb ⊆ Metric.ball 0 1)
    (hmz : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, mfun x = 0)
    (P0 : ∀ x, fderiv ℝ Φ x ((ε + 1 * ‖x‖ ^ 2) • g x) =
      χa x * inner ℝ x (g x) + χb x * inner ℝ e (g x))
    (P1 : ∀ x, (fderiv ℝ χa x x + (d : ℝ) * χa x) * f x + fderiv ℝ χb x e * f x -
      2 * γ⁻¹ * f x * Φ x = f x * mfun x)
    (i1 : Integrable (fun t => fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (i2 : Integrable (fun t => fderiv ℝ Φ t (F t))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (i3 : Integrable (fun t => 2 * γ⁻¹ * f t * Φ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (i4 : Integrable (fun t => G t * Φ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (hid : (∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t - F t)
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) +
      (∫ t, (2 * γ⁻¹ * f t + G t) * Φ t
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) = 0) :
    (∫ t, V t * mfun t) = -(∫ t, fderiv ℝ Φ t (F t)) + ∫ t, G t * Φ t := by
  have hΦz : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Φ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hΦB h))
  have hDΦz : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fderiv ℝ Φ x = 0 :=
    fun x hx => fderiv_of_notMem_tsupport ℝ (fun h => hx (hΦB h))
  obtain ⟨iA1, iA2, hA⟩ := section7_proj_weak_ibp_radial hfg hAs hAc hAB
  obtain ⟨iB1, iB2, hBi⟩ := section7_proj_weak_ibp hfg hBs hBc hBB e
  have r1 : (∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t)
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hDΦz x hx, ContinuousLinearMap.zero_apply])
  have r2 : (∫ t, fderiv ℝ Φ t (F t)
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ∫ t, fderiv ℝ Φ t (F t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hDΦz x hx, ContinuousLinearMap.zero_apply])
  have r3 : (∫ t, 2 * γ⁻¹ * f t * Φ t
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ∫ t, 2 * γ⁻¹ * f t * Φ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hΦz x hx, mul_zero])
  have r4 : (∫ t, G t * Φ t
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ∫ t, G t * Φ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hΦz x hx, mul_zero])
  have i3f : Integrable (fun t => 2 * γ⁻¹ * f t * Φ t) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero i3 (fun x hx => by rw [hΦz x hx, mul_zero])
  have s1 : (∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t - F t)
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      (∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t)
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) -
      ∫ t, fderiv ℝ Φ t (F t)
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← integral_sub i1 i2]
    congr 1
    funext t
    exact map_sub _ _ _
  have s2 : (∫ t, (2 * γ⁻¹ * f t + G t) * Φ t
      ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      (∫ t, 2 * γ⁻¹ * f t * Φ t
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) +
      ∫ t, G t * Φ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← integral_add i3 i4]
    congr 1
    funext t
    ring
  rw [s1, s2, r1, r2, r3, r4] at hid
  have hsplit : (∫ t, fderiv ℝ Φ t ((ε + 1 * ‖t‖ ^ 2) • g t)) =
      (∫ t, χa t * inner ℝ t (g t)) + ∫ t, χb t * inner ℝ e (g t) := by
    rw [← integral_add iA1 iB1]
    congr 1
    funext t
    exact P0 t
  rw [hsplit, hA, hBi] at hid
  have hVf : (∫ t, V t * mfun t) = ∫ t, f t * mfun t :=
    (integral_congr_ae (section7_proj_ae_mul measurableSet_ball hV hmz)).symm
  have iAB : Integrable (fun t => (fderiv ℝ χa t t + (d : ℝ) * χa t) * f t +
      fderiv ℝ χb t e * f t) := iA2.add iB2
  have hfm : (∫ t, f t * mfun t) =
      ((∫ t, (fderiv ℝ χa t t + (d : ℝ) * χa t) * f t) + ∫ t, fderiv ℝ χb t e * f t) -
        ∫ t, 2 * γ⁻¹ * f t * Φ t := by
    rw [← integral_add iA2 iB2, ← integral_sub iAB i3f]
    congr 1
    funext t
    exact (P1 t).symm
  rw [hVf, hfm]
  linarith

theorem section7_proj_cartesian : t7_proj_cartesian_statement := by
  intro n hn ε γ hε hγ vb F G V hred hV ψ hψ hψc hψs
  obtain ⟨δ, hδ, hδ2, hψ0⟩ := section7_proj_support_gap ψ hψc hψs
  have hη := section7_proj_eta_contDiff ψ hψ δ hδ hδ2 hψ0
  have hη0 := section7_proj_eta_zero ψ δ hδ hδ2 hψ0
  generalize section7_proj_eta ψ = η at hη hη0 ⊢
  have hq : (1 - δ) ^ 2 < 1 := by nlinarith
  have hη1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hη10 := section7_proj_deriv_zero η _ _ hη0
  have hη20 := section7_proj_deriv_zero (deriv η) _ _ hη10
  have hηD : Differentiable ℝ η := hη.differentiable (by simp)
  have hη1D : Differentiable ℝ (deriv η) := hη1.differentiable (by simp)
  have ha : ContDiff ℝ ∞ (fun s : ℝ => 2 * (ε + s) * deriv η s) :=
    (contDiff_const.mul (contDiff_const.add contDiff_id)).mul hη1
  have hb : ContDiff ℝ ∞ (fun s : ℝ => (ε + s) * η s) := (contDiff_const.add contDiff_id).mul hη
  have ha0 : ∀ s, (s < δ ^ 2 ∨ (1 - δ) ^ 2 < s) → 2 * (ε + s) * deriv η s = 0 :=
    fun s hs => by rw [hη10 s hs, mul_zero]
  have hb0 : ∀ s, (s < δ ^ 2 ∨ (1 - δ) ^ 2 < s) → (ε + s) * η s = 0 :=
    fun s hs => by rw [hη0 s hs, mul_zero]
  have hda : ∀ s, deriv (fun s : ℝ => 2 * (ε + s) * deriv η s) s =
      2 * deriv η s + 2 * (ε + s) * deriv (deriv η) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => 2 * (ε + s)) 2 s := by
      simpa using ((hasDerivAt_id s).const_add ε).const_mul (2 : ℝ)
    exact (h1.mul (hη1D s).hasDerivAt).deriv
  have hdb : ∀ s, deriv (fun s : ℝ => (ε + s) * η s) s = η s + (ε + s) * deriv η s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => ε + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add ε
    exact ((h1.mul (hηD s).hasDerivAt).congr_deriv (by ring)).deriv
  have hm0 : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      x (t7j1 n hn) * section7_proj_m n ε γ η (‖x‖ ^ 2) = 0 := by
    intro x hx
    have h1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h2 : (1 - δ) ^ 2 < ‖x‖ ^ 2 := by nlinarith
    simp [section7_proj_m, hη0 _ (Or.inr h2), hη10 _ (Or.inr h2), hη20 _ (Or.inr h2)]
  have hcoord := section7_proj_coord_contDiff (t7j1 n hn)
  obtain ⟨hΦs, hΦc, hΦt, hKB⟩ :=
    section7_proj_radial_test η hη _ _ hq hη0 (fun x => x (t7j1 n hn)) hcoord
  obtain ⟨hAs, hAc, hAt, -⟩ := section7_proj_radial_test (fun s => 2 * (ε + s) * deriv η s) ha
    _ _ hq ha0 (fun x => x (t7j1 n hn)) hcoord
  obtain ⟨hBs, hBc, hBt, -⟩ := section7_proj_radial_test (d := n - 1) (fun s => (ε + s) * η s) hb
    _ _ hq hb0 (fun _ => (1 : ℝ)) contDiff_const
  obtain ⟨-, -, hred3⟩ := hred
  obtain ⟨i1, i2, i3, i4, hid⟩ := hred3 _ hΦs hΦc (hΦt.trans hKB)
  have hdn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  exact section7_proj_cartesian_core ε γ
    (fun x => η (‖x‖ ^ 2) * x (t7j1 n hn))
    (fun x => (fun s => 2 * (ε + s) * deriv η s) (‖x‖ ^ 2) * x (t7j1 n hn))
    (fun x => (fun s => (ε + s) * η s) (‖x‖ ^ 2) * 1)
    (fun x => x (t7j1 n hn) * section7_proj_m n ε γ η (‖x‖ ^ 2))
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) V G
    (vb.val.snd : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) F
    (EuclideanSpace.single (t7j1 n hn) (1 : ℝ)) vb.property hV (hΦt.trans hKB)
    hAs hAc (hAt.trans hKB) hBs hBc (hBt.trans hKB) hm0
    (fun x => section7_proj_point_flux (t7j1 n hn) ε η hηD x _)
    (fun x => section7_proj_point_div (t7j1 n hn) n hdn ε γ η _ _
      (ha.differentiable (by simp)) (hb.differentiable (by simp)) (fun _ => rfl) (fun _ => rfl)
      hda hdb x _)
    i1 i2 i3 i4 hid

end PaperFormalization.Internal

end
