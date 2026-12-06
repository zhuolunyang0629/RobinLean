module

public import PaperFormalization.Internal.Section7MainStatementsRadial
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Theorem 1.2, supercritical radial ODE: extension of the normalized solution to `(0,1)` (Section7MainOdeExtend)

Extension step of the supercritical radial ODE: `ĥ(r) = h_{ε/4}(r/2)/(2 h_{ε/4}(1/4))` solves the radial equation at `ε`
on `(0,1)` (scaling `L_ε[f(·/2)](r) = ¼ (L_{ε/4} f)(r/2)`) and equals `h` on `[0,1/2]` by the uniqueness. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_scale_L (n : ℕ) {ε γ μ : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hL : deriv (deriv f) (1 / 2 * r) +
        (((n : ℝ) - 2) / (1 / 2 * r) + 2 * (1 / 2 * r) / (ε / 4 + (1 / 2 * r) ^ 2)) *
          deriv f (1 / 2 * r) -
        (((n : ℝ) - 2) / (1 / 2 * r) ^ 2 + (2 / γ) * (1 / (ε / 4 + (1 / 2 * r) ^ 2))) *
          f (1 / 2 * r) = 0) :
    deriv (deriv (fun x => μ * f (1 / 2 * x))) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv (fun x => μ * f (1 / 2 * x)) r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * (μ * f (1 / 2 * r)) = 0 := by
  have d1 : deriv (fun x => μ * f (1 / 2 * x)) = fun x => μ * ((1 / 2) * deriv f (1 / 2 * x)) := by
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have d2 : deriv (deriv (fun x => μ * f (1 / 2 * x))) r =
      μ * ((1 / 2) * ((1 / 2) * deriv (deriv f) (1 / 2 * r))) := by
    rw [d1, deriv_const_mul_field, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  rw [d2, d1]
  have hε1 : 0 < ε + r ^ 2 := by positivity
  have hε2 : 0 < ε / 4 + (1 / 2 * r) ^ 2 := by positivity
  have key : μ * ((1 / 2) * ((1 / 2) * deriv (deriv f) (1 / 2 * r))) +
      (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * (μ * ((1 / 2) * deriv f (1 / 2 * r))) -
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * (μ * f (1 / 2 * r)) =
      μ / 4 * (deriv (deriv f) (1 / 2 * r) +
        (((n : ℝ) - 2) / (1 / 2 * r) + 2 * (1 / 2 * r) / (ε / 4 + (1 / 2 * r) ^ 2)) *
          deriv f (1 / 2 * r) -
        (((n : ℝ) - 2) / (1 / 2 * r) ^ 2 + (2 / γ) * (1 / (ε / 4 + (1 / 2 * r) ^ 2))) *
          f (1 / 2 * r)) := by
    field_simp
    ring
  rw [key, hL, mul_zero]

theorem section7_ode_extend (hODE : radial_ode_statement) (n : ℕ) (hn : 2 ≤ n) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 1 < γ) {h : ℝ → ℝ} (hnorm : t7_ode_normalized n ε γ h) :
    ∃ e : ℝ → ℝ, ContinuousOn e (Set.Ico 0 1) ∧ ContDiffOn ℝ ∞ e (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv e) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv e r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * e r = 0) ∧
      e 0 = 0 ∧ (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < e r) ∧ Set.EqOn e h (Set.Icc 0 (1 / 2)) := by
  obtain ⟨C', -, hall'⟩ := hODE n hn (ε / 4) (by positivity)
  obtain ⟨f, hfc, hfs, hfL, hf0, -, -, hfb, -⟩ := hall' γ hγ
  have hq : 1 / 4 < f (1 / 4) := (hfb (1 / 4) ⟨by norm_num, by norm_num⟩).1
  have hq0 : 0 < f (1 / 4) := by linarith
  set μ : ℝ := 1 / (2 * f (1 / 4)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hmaps : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 / 2 * x ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : ContinuousOn (fun x => μ * f (1 / 2 * x)) (Set.Ico 0 1) :=
    continuousOn_const.mul (hfc.comp (continuousOn_const.mul continuousOn_id)
      (fun x hx => ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩))
  have hs : ContDiffOn ℝ ∞ (fun x => μ * f (1 / 2 * x)) (Set.Ioo 0 1) :=
    contDiffOn_const.mul (hfs.comp (contDiffOn_const.mul contDiffOn_id)
      (fun x hx => Set.Ioo_subset_Ioc_self (hmaps x hx)))
  have hL : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (fun x => μ * f (1 / 2 * x))) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv (fun x => μ * f (1 / 2 * x)) r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * (μ * f (1 / 2 * r)) = 0 :=
    fun r hr => section7_ode_scale_L n hε hr.1 (hfL (1 / 2 * r) (hmaps r hr))
  have h0 : μ * f (1 / 2 * 0) = 0 := by simp [hf0]
  have hpos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < μ * f (1 / 2 * r) := fun r hr => by
    have := (hfb (1 / 2 * r) (hmaps r hr)).1
    have : 0 < f (1 / 2 * r) := by linarith [(hmaps r hr).1]
    positivity
  refine ⟨fun x => μ * f (1 / 2 * x), hc, hs, hL, h0, hpos, ?_⟩
  obtain ⟨C, -, hall⟩ := hODE n hn ε hε
  obtain ⟨h₀, -, -, -, -, -, huniq, -, -⟩ := hall γ hγ
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm
  have hhalf : μ * f (1 / 2 * (1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, hμ]
    field_simp
  intro x hx
  have e1 := huniq (fun x => μ * f (1 / 2 * x))
    (hc.mono (Set.Icc_subset_Ico_right (by norm_num)))
    (hs.mono (Set.Ioc_subset_Ioo_right (by norm_num)))
    (fun r hr => hL r ⟨hr.1, by linarith [hr.2]⟩) h0 hhalf hx
  have e2 := huniq h hhc hhs hhL hh0 hhhalf hx
  exact e1.trans e2.symm

end PaperFormalization.Internal

end
