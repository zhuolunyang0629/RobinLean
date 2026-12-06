module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperFormalization.Internal.ODEComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Uniqueness for a scalar boundary-value equation

This conditional helper compares two already supplied solutions. It neither constructs
a solution nor establishes the coefficient and regularity hypotheses for a source ODE.
Only interior derivatives are required.
-/

public section

open Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Smooth solutions of the same scalar second-order equation with strictly negative
zeroth-order coefficient and matching endpoint values agree on the closed interval. -/
theorem eqOn_Icc_of_deriv2_add_mul_deriv_sub_mul_eq_zero
    (a b : ℝ) (f g p q : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_smooth : ContDiffOn ℝ ∞ f (Ioo a b))
    (hg_smooth : ContDiffOn ℝ ∞ g (Ioo a b))
    (hq : ∀ x ∈ Ioo a b, 0 < q x)
    (hf_eq : ∀ x ∈ Ioo a b,
      deriv (deriv f) x + p x * deriv f x - q x * f x = 0)
    (hg_eq : ∀ x ∈ Ioo a b,
      deriv (deriv g) x + p x * deriv g x - q x * g x = 0)
    (ha : f a = g a) (hb : f b = g b) :
    EqOn f g (Icc a b) := by
  have regularity (u : ℝ → ℝ) (hu : ContDiffOn ℝ ∞ u (Ioo a b)) :
      (∀ x ∈ Ioo a b, DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv u) x) := by
    obtain ⟨hdu, hdu_smooth⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hu
    have hddu := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hdu_smooth).1
    exact ⟨fun x hx => hdu.differentiableAt (isOpen_Ioo.mem_nhds hx),
      fun x hx => hddu.differentiableAt (isOpen_Ioo.mem_nhds hx)⟩
  have comparison (u v : ℝ → ℝ)
      (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
      (hu_smooth : ContDiffOn ℝ ∞ u (Ioo a b))
      (hv_smooth : ContDiffOn ℝ ∞ v (Ioo a b))
      (hu_eq : ∀ x ∈ Ioo a b,
        deriv (deriv u) x + p x * deriv u x - q x * u x = 0)
      (hv_eq : ∀ x ∈ Ioo a b,
        deriv (deriv v) x + p x * deriv v x - q x * v x = 0)
      (ha_uv : u a = v a) (hb_uv : u b = v b) :
      ∀ x ∈ Icc a b, u x ≤ v x := by
    obtain ⟨hdu, hddu⟩ := regularity u hu_smooth
    obtain ⟨hdv, hddv⟩ := regularity v hv_smooth
    obtain ⟨hdw, hddw⟩ := regularity (fun x => u x - v x) (hu_smooth.sub hv_smooth)
    have hderiv : EqOn (deriv (fun x => u x - v x))
        (fun x => deriv u x - deriv v x) (Ioo a b) := by
      intro x hx
      exact deriv_fun_sub (hdu x hx) (hdv x hx)
    have hderiv2 (x : ℝ) (hx : x ∈ Ioo a b) :
        deriv (deriv (fun y => u y - v y)) x =
          deriv (deriv u) x - deriv (deriv v) x := by
      rw [hderiv.deriv isOpen_Ioo hx]
      exact deriv_fun_sub (hddu x hx) (hddv x hx)
    have heq (x : ℝ) (hx : x ∈ Ioo a b) :
        deriv (deriv (fun y => u y - v y)) x +
          p x * deriv (fun y => u y - v y) x - q x * (u x - v x) = 0 := by
      rw [hderiv2 x hx, hderiv hx]
      calc
        deriv (deriv u) x - deriv (deriv v) x +
            p x * (deriv u x - deriv v x) - q x * (u x - v x) =
            (deriv (deriv u) x + p x * deriv u x - q x * u x) -
              (deriv (deriv v) x + p x * deriv v x - q x * v x) := by ring
        _ = 0 := by rw [hu_eq x hx, hv_eq x hx, sub_self]
    have hnonpos := nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
      a b (fun x => u x - v x) p q (hu.sub hv) hdw hddw hq
      (fun x hx => (heq x hx).ge) (sub_nonpos.mpr ha_uv.le) (sub_nonpos.mpr hb_uv.le)
    exact fun x hx => sub_nonpos.mp (hnonpos x hx)
  intro x hx
  exact le_antisymm
    (comparison f g hf hg hf_smooth hg_smooth hf_eq hg_eq ha hb x hx)
    (comparison g f hg hf hg_smooth hf_smooth hg_eq hf_eq ha.symm hb.symm x hx)

end PaperFormalization.Internal
