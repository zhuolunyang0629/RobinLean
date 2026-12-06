module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.EulerParameters
import PaperFormalization.Internal.ODEStrictComparison
import PaperFormalization.Internal.RadialEulerAlgebra
import PaperFormalization.Internal.RadialPowerCalculus
import PaperFormalization.Internal.RadialBarrierSign
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First radial lower barrier under explicit interior positivity

This internal comparison helper preserves the source solution class and its
all-positive-epsilon range. The additional interior-positivity premise must
be discharged from the proved prior ODE result and interval uniqueness before
this helper is used in a source-facing proof. It is not a source assumption.
-/

set_option autoImplicit false

public section

open Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A positive normalized radial solution lies strictly above the first
power barrier. The extra `hpos` premise is an internal comparison obligation;
the source application must derive it from the prior solution theorem and
uniqueness. The endpoint at zero is retained as part of the source class. -/
theorem radial_lower_barrier_of_solution_and_pos
    (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ) (hε : 0 < ε) (hγ : 1 < γ)
    (h : ℝ → ℝ)
    (hcont : ContinuousOn h (Icc (0 : ℝ) (1 / 2)))
    (hsmooth : ContDiffOn ℝ ∞ h (Ioc (0 : ℝ) (1 / 2)))
    (hode : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      deriv (deriv h) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv h r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * h r = 0)
    (_hzero : h 0 = 0) (hhalf : h (1 / 2) = 1 / 2)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), 0 < h r) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      Real.rpow 2 (α - 1) *
        max (Real.rpow r α - Real.rpow (2 * Real.sqrt ε) α) 0 < h r := by
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let R : ℝ := 1 / 2
  let s : ℝ := 2 * Real.sqrt ε
  let K : ℝ := Real.rpow s α
  let c : ℝ := Real.rpow 2 (α - 1)
  let w : ℝ → ℝ := fun x => Real.rpow x α - K
  let v : ℝ → ℝ := fun x => c * w x
  let u : ℝ → ℝ := fun x => v x - h x
  let p : ℝ → ℝ := fun x => ((n : ℝ) - 2) / x + 2 * x / (ε + x ^ 2)
  let q : ℝ → ℝ := fun x =>
    ((n : ℝ) - 2) / x ^ 2 + (2 / γ) * (1 / (ε + x ^ 2))
  change ∀ r ∈ Ioo (0 : ℝ) R, c * max (Real.rpow r α - K) 0 < h r
  have hα : 0 < α ∧ α < 1 ∧
      α ^ 2 + ((n : ℝ) - 1) * α = (n : ℝ) - 2 + 2 / γ :=
    alpha_pos_lt_one_and_quadratic n hn γ hγ
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hs : 0 < s := mul_pos (by norm_num) (Real.sqrt_pos.mpr hε)
  have hK : 0 < K := Real.rpow_pos_of_pos hs α
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) (α - 1)
  have hRpower : c * Real.rpow R α = R := by
    have hc_eq : c = Real.rpow 2 α / 2 := by
      dsimp only [c]
      simpa only [Real.rpow_eq_pow] using
        Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0) α
    have hR_eq : Real.rpow R α = 1 / Real.rpow 2 α := by
      dsimp only [R]
      simpa only [Real.rpow_eq_pow, Real.one_rpow] using
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) α
    have hpow_ne : Real.rpow 2 α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
    rw [hc_eq, hR_eq]
    calc
      (Real.rpow 2 α / 2) * (1 / Real.rpow 2 α) =
          (Real.rpow 2 α / Real.rpow 2 α) / 2 := by ring
      _ = R := by rw [div_self hpow_ne]
  have hpower_smooth : ContDiffOn ℝ ∞ (fun x : ℝ => Real.rpow x α) (Ioi 0) := by
    have hp : ContDiffOn ℝ ∞ (fun x : ℝ => x ^ α) (Ioi 0) :=
      (contDiffOn_id : ContDiffOn ℝ ∞ (id : ℝ → ℝ) (Ioi 0)).rpow_const_of_ne
        (fun x hx => hx.ne')
    simpa only [Real.rpow_eq_pow] using hp
  have hw_smooth : ContDiffOn ℝ ∞ w (Ioi 0) :=
    hpower_smooth.sub contDiffOn_const
  have hv_smooth : ContDiffOn ℝ ∞ v (Ioi 0) :=
    contDiffOn_const.mul hw_smooth
  have hvderiv : deriv v = fun x => c * deriv w x := deriv_const_mul_field' c
  have hvderiv2 : deriv (deriv v) = fun x => c * deriv (deriv w) x := by
    rw [hvderiv]
    exact deriv_const_mul_field' c
  intro r hr
  by_cases hrs : r ≤ s
  · have hpow : Real.rpow r α ≤ K := by
      change Real.rpow r α ≤ Real.rpow s α
      simpa only [Real.rpow_eq_pow] using Real.rpow_le_rpow hr.1.le hrs hα.1.le
    rw [max_eq_right (sub_nonpos.mpr hpow), mul_zero]
    exact hpos r hr
  · have hsr : s < r := lt_of_not_ge hrs
    have hsR : s < R := hsr.trans hr.2
    have hcc : Icc s R ⊆ Icc (0 : ℝ) R :=
      fun _ hx => ⟨hs.le.trans hx.1, hx.2⟩
    have hclosed_pos : Icc s R ⊆ Ioi (0 : ℝ) :=
      fun _ hx => hs.trans_le hx.1
    have hopen_pos : Ioo s R ⊆ Ioi (0 : ℝ) :=
      fun _ hx => hs.trans hx.1
    have hh_smooth : ContDiffOn ℝ ∞ h (Ioo s R) :=
      hsmooth.mono (fun _ hx => ⟨hs.trans hx.1, hx.2.le⟩)
    have hv_smooth_open : ContDiffOn ℝ ∞ v (Ioo s R) := hv_smooth.mono hopen_pos
    have hu_smooth : ContDiffOn ℝ ∞ u (Ioo s R) := hv_smooth_open.sub hh_smooth
    have hu_cont : ContinuousOn u (Icc s R) :=
      (hv_smooth.continuousOn.mono hclosed_pos).sub (hcont.mono hcc)
    have regularity (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioo s R)) :
        (∀ x ∈ Ioo s R, DifferentiableAt ℝ f x) ∧
          (∀ x ∈ Ioo s R, DifferentiableAt ℝ (deriv f) x) := by
      obtain ⟨hdf, hdf_smooth⟩ :=
        (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hf
      have hddf := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hdf_smooth).1
      exact ⟨fun x hx => hdf.differentiableAt (isOpen_Ioo.mem_nhds hx),
        fun x hx => hddf.differentiableAt (isOpen_Ioo.mem_nhds hx)⟩
    obtain ⟨hdv, hddv⟩ := regularity v hv_smooth_open
    obtain ⟨hdh, hddh⟩ := regularity h hh_smooth
    obtain ⟨hdu, hddu⟩ := regularity u hu_smooth
    have huderiv : EqOn (deriv u) (fun x => deriv v x - deriv h x) (Ioo s R) := by
      intro x hx
      exact deriv_fun_sub (hdv x hx) (hdh x hx)
    have huderiv2 (x : ℝ) (hx : x ∈ Ioo s R) :
        deriv (deriv u) x = deriv (deriv v) x - deriv (deriv h) x := by
      rw [huderiv.deriv isOpen_Ioo hx]
      exact deriv_fun_sub (hddv x hx) (hddh x hx)
    have hLw (x : ℝ) (hx : x ∈ Ioo s R) :
        0 < deriv (deriv w) x + p x * deriv w x - q x * w x := by
      have hid : deriv (deriv w) x + p x * deriv w x - q x * w x =
          -2 * ε * (α - 1 / γ) * Real.rpow x (α - 2) / (ε + x ^ 2) +
            (((n : ℝ) - 2) / x ^ 2 + (2 / γ) / (ε + x ^ 2)) * K :=
        radial_operator_rpow_sub_const α K (n : ℝ) γ ε x
          (hs.trans hx.1) hε hγpos hα.2.2
      rw [hid]
      exact radial_power_barrier_residual_pos n hn γ ε x hγ hε hx.1
    have hLv (x : ℝ) (hx : x ∈ Ioo s R) :
        0 < deriv (deriv v) x + p x * deriv v x - q x * v x := by
      calc
        0 < c * (deriv (deriv w) x + p x * deriv w x - q x * w x) :=
          mul_pos hc (hLw x hx)
        _ = deriv (deriv v) x + p x * deriv v x - q x * v x := by
          rw [hvderiv2, hvderiv]
          change c * (deriv (deriv w) x + p x * deriv w x - q x * w x) =
            c * deriv (deriv w) x + p x * (c * deriv w x) - q x * (c * w x)
          ring
    have hLu (x : ℝ) (hx : x ∈ Ioo s R) :
        0 < deriv (deriv u) x + p x * deriv u x - q x * u x := by
      have hh_eq : deriv (deriv h) x + p x * deriv h x - q x * h x = 0 :=
        hode x ⟨hs.trans hx.1, hx.2⟩
      rw [huderiv2 x hx, huderiv hx]
      have hsplit : deriv (deriv v) x - deriv (deriv h) x +
          p x * (deriv v x - deriv h x) - q x * u x =
          (deriv (deriv v) x + p x * deriv v x - q x * v x) -
            (deriv (deriv h) x + p x * deriv h x - q x * h x) := by
        dsimp only [u]
        ring
      rw [hsplit, hh_eq, sub_zero]
      exact hLv x hx
    have hus : u s ≤ 0 := by
      change c * (K - K) - h s ≤ 0
      simp only [sub_self, mul_zero, zero_sub]
      exact neg_nonpos.mpr (hpos s ⟨hs, hsR⟩).le
    have huR : u R ≤ 0 := by
      change c * (Real.rpow R α - K) - h R ≤ 0
      rw [mul_sub, hRpower, hhalf]
      change R - c * K - R ≤ 0
      have hprod : 0 < c * K := mul_pos hc hK
      linarith only [hprod]
    have huneg := neg_on_Ioo_of_deriv2_add_mul_deriv_sub_mul_pos s R u p q
      hu_cont hdu hddu
      (fun x _ => radial_ode_zeroth_coefficient_pos n hn γ ε x hγpos hε)
      hLu hus huR
    have hpow_strict : K < Real.rpow r α := by
      change Real.rpow s α < Real.rpow r α
      simpa only [Real.rpow_eq_pow] using Real.rpow_lt_rpow hs.le hsr hα.1
    rw [max_eq_left (sub_nonneg.mpr hpow_strict.le)]
    exact sub_neg.mp (huneg r ⟨hsr, hr.2⟩)

end PaperFormalization.Internal
