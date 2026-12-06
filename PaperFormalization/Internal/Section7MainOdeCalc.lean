module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Theorem 1.2, homogeneous radial ODE: calculus for the integrated radial equation (Section7MainOdeCalc)

Generic one-dimensional calculus used by the radial ODE steps: bootstrapping the integrated homogeneous
equation `k b − k a = ∫ₐᵇ (κ₀ + ∫_{x₀}^τ ρck)/ρ` to `C^∞` and to the classical equation, linearity of
second derivatives, and the logarithmic derivative of the weight `ρ(r) = r^{n−2}(ε + r²)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_smooth_system {S : Set ℝ} (hS : IsOpen S)
    {u v b d : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b S) (hd : ContDiffOn ℝ ∞ d S)
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hdu : ∀ x ∈ S, HasDerivAt u (b x * v x) x)
    (hdv : ∀ x ∈ S, HasDerivAt v (d x * u x) x) :
    ContDiffOn ℝ ∞ u S ∧ ContDiffOn ℝ ∞ v S := by
  have huD : DifferentiableOn ℝ u S := fun x hx =>
    (hdu x hx).differentiableAt.differentiableWithinAt
  have hvD : DifferentiableOn ℝ v S := fun x hx =>
    (hdv x hx).differentiableAt.differentiableWithinAt
  have hfinite : ∀ n : ℕ, ContDiffOn ℝ n u S ∧ ContDiffOn ℝ n v S := by
    intro n
    induction n with
    | zero => exact ⟨contDiffOn_zero.mpr hu, contDiffOn_zero.mpr hv⟩
    | succ n ih =>
      have hbN : ContDiffOn ℝ (n : ℕ) b S := hb.of_le (by simp)
      have hdN : ContDiffOn ℝ (n : ℕ) d S := hd.of_le (by simp)
      have huN : ContDiffOn ℝ (n : ℕ) (deriv u) S :=
        (hbN.mul ih.2).congr (fun x hx => (hdu x hx).deriv)
      have hvN : ContDiffOn ℝ (n : ℕ) (deriv v) S :=
        (hdN.mul ih.1).congr (fun x hx => (hdv x hx).deriv)
      constructor
      · rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
          contDiffOn_succ_iff_deriv_of_isOpen hS]
        exact ⟨huD, by simp, huN⟩
      · rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
          contDiffOn_succ_iff_deriv_of_isOpen hS]
        exact ⟨hvD, by simp, hvN⟩
  exact ⟨contDiffOn_infty.mpr (fun n => (hfinite n).1),
    contDiffOn_infty.mpr (fun n => (hfinite n).2)⟩

theorem section7_ode_hasDerivAt_primitive {S : Set ℝ} (hS : IsOpen S) (hS' : S.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    HasDerivAt (fun u => ∫ t in x₀..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hS'.uIcc_subset hx₀ hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hS x hx) (hf.continuousAt (hS.mem_nhds hx))

/-- Integrated homogeneous radial equation ⇒ `C^∞` and the classical equation `(ρk′)′ = ρck`. -/
theorem section7_ode_integrated_smooth {S : Set ℝ} (hS : IsOpen S) (hS' : S.OrdConnected)
    {ρ c k : ℝ → ℝ} {κ₀ x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hρ : ContDiffOn ℝ ∞ ρ S) (hρ0 : ∀ x ∈ S, ρ x ≠ 0) (hc : ContDiffOn ℝ ∞ c S)
    (hk : ContinuousOn k S)
    (hint : ∀ a ∈ S, ∀ b ∈ S,
      k b - k a = ∫ τ in a..b, (κ₀ + ∫ σ in x₀..τ, ρ σ * c σ * k σ) / ρ τ) :
    ContDiffOn ℝ ∞ k S ∧
      ∀ r ∈ S, deriv (deriv k) r + (deriv ρ r / ρ r) * deriv k r - c r * k r = 0 := by
  have hgc : ContinuousOn (fun σ => ρ σ * c σ * k σ) S :=
    (hρ.continuousOn.mul hc.continuousOn).mul hk
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ, Φ = fun τ => κ₀ + ∫ σ in x₀..τ, ρ σ * c σ * k σ := ⟨_, rfl⟩
  have hΦd : ∀ x ∈ S, HasDerivAt Φ (ρ x * c x * k x) x := by
    intro x hx
    subst hΦdef
    exact (section7_ode_hasDerivAt_primitive hS hS' hgc hx₀ hx).const_add κ₀
  have hΦc : ContinuousOn Φ S := fun x hx => (hΦd x hx).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun τ => Φ τ / ρ τ) S := hΦc.div hρ.continuousOn hρ0
  have hint' : ∀ b ∈ S, k b = k x₀ + ∫ τ in x₀..b, Φ τ / ρ τ := by
    intro b hb
    have := hint x₀ hx₀ b hb
    subst hΦdef
    linarith
  have hkd : ∀ x ∈ S, HasDerivAt k (Φ x / ρ x) x := by
    intro x hx
    have h1 : HasDerivAt (fun b => k x₀ + ∫ τ in x₀..b, Φ τ / ρ τ) (Φ x / ρ x) x :=
      (section7_ode_hasDerivAt_primitive hS hS' hFc hx₀ hx).const_add (k x₀)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hx] with b hb using hint' b hb
  have hb : ContDiffOn ℝ ∞ (fun x => 1 / ρ x) S := contDiffOn_const.div hρ hρ0
  have hd : ContDiffOn ℝ ∞ (fun x => ρ x * c x) S := hρ.mul hc
  have hsm := section7_ode_smooth_system hS hb hd hk hΦc
    (fun x hx => by
      have := hkd x hx
      rwa [one_div_mul_eq_div])
    (fun x hx => hΦd x hx)
  refine ⟨hsm.1, fun r hr => ?_⟩
  have hderk : ∀ x ∈ S, deriv k x = Φ x / ρ x := fun x hx => (hkd x hx).deriv
  have hρd : HasDerivAt ρ (deriv ρ r) r :=
    ((hρ.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hr)).hasDerivAt
  have hFd : HasDerivAt (fun x => Φ x / ρ x)
      ((ρ r * c r * k r * ρ r - Φ r * deriv ρ r) / ρ r ^ 2) r :=
    (hΦd r hr).div hρd (hρ0 r hr)
  have hdd : deriv (deriv k) r = (ρ r * c r * k r * ρ r - Φ r * deriv ρ r) / ρ r ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun x => Φ x / ρ x)
      (by filter_upwards [hS.mem_nhds hr] with x hx using hderk x hx)]
    exact hFd.deriv
  rw [hdd, hderk r hr]
  have := hρ0 r hr
  field_simp
  ring

/-- Linearity of the first and second derivatives for `f + a g` with `f, g` smooth on an open set. -/
theorem section7_ode_deriv_combo {S : Set ℝ} (hS : IsOpen S) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) (a : ℝ) {r : ℝ} (hr : r ∈ S) :
    deriv (fun x => f x + a * g x) r = deriv f r + a * deriv g r ∧
    deriv (deriv (fun x => f x + a * g x)) r = deriv (deriv f) r + a * deriv (deriv g) r := by
  have hfd : ∀ x ∈ S, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)
  have hgd : ∀ x ∈ S, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)
  have hf' : ContDiffOn ℝ 1 (deriv f) S := hf.deriv_of_isOpen hS (by simp)
  have hg' : ContDiffOn ℝ 1 (deriv g) S := hg.deriv_of_isOpen hS (by simp)
  have hfd' : DifferentiableAt ℝ (deriv f) r :=
    (hf'.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hr)
  have hgd' : DifferentiableAt ℝ (deriv g) r :=
    (hg'.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hr)
  have hEq : ∀ x ∈ S, deriv (fun x => f x + a * g x) x = deriv f x + a * deriv g x := by
    intro x hx
    rw [deriv_fun_add (hfd x hx) ((hgd x hx).const_mul a), deriv_const_mul a (hgd x hx)]
  refine ⟨hEq r hr, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (f := fun x => deriv f x + a * deriv g x)
    (by filter_upwards [hS.mem_nhds hr] with x hx using hEq x hx)]
  rw [deriv_fun_add hfd' (hgd'.const_mul a), deriv_const_mul a hgd']

/-! ## The radial weight `ρ(r) = r^{n-2}(ε + r²)` -/

theorem section7_ode_rho_hasDerivAt (m : ℕ) (ε r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ m * (ε + r ^ 2))
      ((m : ℝ) * r ^ (m - 1) * (ε + r ^ 2) + r ^ m * (2 * r)) r := by
  have h2 : HasDerivAt (fun r : ℝ => ε + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add ε
  exact (hasDerivAt_pow m r).mul h2

theorem section7_ode_rho_logderiv (n : ℕ) (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r / (r ^ (n - 2) * (ε + r ^ 2)) =
      ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, (section7_ode_rho_hasDerivAt m ε r).deriv]
  have hε2 : 0 < ε + r ^ 2 := by positivity
  have hrm : 0 < r ^ m := pow_pos hr m
  push_cast
  rcases m with _ | j
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

theorem section7_ode_rho_contDiff (m : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ => r ^ m * (ε + r ^ 2)) :=
  (contDiff_id.pow m).mul (contDiff_const.add (contDiff_id.pow 2))

theorem section7_ode_c_contDiffOn (n : ℕ) {ε : ℝ} (hε : 0 < ε) (γ : ℝ) :
    ContDiffOn ℝ ∞ (fun r : ℝ => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
      (Set.Ioi 0) := by
  apply ContDiffOn.add
  · exact contDiffOn_const.div (contDiffOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (Set.mem_Ioi.mp hx)))
  · exact contDiffOn_const.mul (contDiffOn_const.div (contDiffOn_const.add (contDiffOn_id.pow 2))
      (fun x _ => by positivity))

end PaperFormalization.Internal

end
