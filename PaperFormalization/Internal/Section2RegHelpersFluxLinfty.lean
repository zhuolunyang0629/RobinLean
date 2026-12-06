module

public import PaperFormalization.Internal.Section2RegHelpersTraceContraction
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open PaperFormalization.Section2
open scoped ENNReal

namespace PaperFormalization.Internal

local notation "E" => section2_a32_space
local notation "O" => section2_a32_opens
local notation "sigma" => section2_a32_surface

/-- The Robin trace jump has the coefficient required by the inclusion flux route. -/
theorem section2_flux_linf : ∀
    (n : ℕ) (hn : 2 ≤ n) (Ω : O n) (D : Fin 2 → O n)
    (hΩb : Bornology.IsBounded (Ω : Set (E n)))
    (hΩL : Geometry.has_lipschitz_boundary Ω)
    (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hDin : ∀ i, (D i : Set (E n)) ⊆ Ω)
    (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (E n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (E n)), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (E n)),
      ∀ y ∈ (D 1 : Set (E n)), ε ≤ dist x y)
    (hΩc : IsConnected (Ω : Set (E n))) (hDc : ∀ i, IsConnected (D i : Set (E n)))
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 (sigma Ω))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
  let U : O n := ⟨(Ω : Set (E n)) \ closure ((D 0 : Set (E n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let V : O n := D 0 ⊔ D 1
  let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let Tp := boundary_trace n hn U geom.1.1 geom.1.2
  let Tm := boundary_trace n hn V geom.2.1 geom.2.2
  ∀ i : Fin 2,
    eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ)) ∞ (sigma (D i)) ≤
      ENNReal.ofReal (2 / (k i * γ)) * eLpNorm φ ∞ (sigma Ω) := by
  intro n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hsol
  dsimp only
  let U : O n := ⟨(Ω : Set (E n)) \ closure ((D 0 : Set (E n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let V : O n := D 0 ⊔ D 1
  let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let up : ↥(h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let Tp := boundary_trace n hn U geom.1.1 geom.1.2
  let Tm := boundary_trace n hn V geom.2.1 geom.2.2
  have hMeasures := section2_boundary_measure_le n Ω D hΩb hΩL hDL hDin hclear hgap
  have hUbound := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL
    hDin hclear hgap hΩc hDc γ hγ k hk φ u hsol
  have hTpAll := section2_trace_linf_contraction n hn U geom.1.1 geom.1.2 up
  have hTmAll := section2_trace_linf_contraction n hn V geom.2.1 geom.2.2 um
  intro i
  have hμDU := (hMeasures.2 i).1
  have hμDV := (hMeasures.2 i).2
  have hTp : eLpNorm (fun x => Tp up x) ∞ (sigma (D i)) ≤ eLpNorm φ ∞ (sigma Ω) := by
    have hmono := eLpNorm_mono_measure (p := ∞) (fun x => Tp up x) hμDU
    exact hmono.trans (hTpAll.trans hUbound.1)
  have hTm : eLpNorm (fun x => Tm um x) ∞ (sigma (D i)) ≤ eLpNorm φ ∞ (sigma Ω) := by
    have hmono := eLpNorm_mono_measure (p := ∞) (fun x => Tm um x) hμDV
    exact hmono.trans (hTmAll.trans hUbound.2)
  let f : E n → ℝ := fun x => Tp up x - Tm um x
  have hsub : eLpNorm f ∞ (sigma (D i)) ≤
      eLpNorm φ ∞ (sigma Ω) + eLpNorm φ ∞ (sigma Ω) := by
    simpa only [f, Pi.sub_def] using (eLpNorm_sub_le (p := ∞) (μ := sigma (D i)) (by norm_num)).trans
      (add_le_add hTp hTm)
  have hscale : eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ)) ∞
      (sigma (D i)) = ‖(k i * γ)⁻¹‖ₑ * eLpNorm f ∞ (sigma (D i)) := by
    have hfun : (fun x => (Tp up x - Tm um x) / (k i * γ)) =
        (k i * γ)⁻¹ • f := by
      funext x
      simp [f, div_eq_mul_inv, mul_comm]
    rw [hfun, eLpNorm_const_smul]
  have hcoef : ‖(k i * γ)⁻¹‖ₑ = ENNReal.ofReal (1 / (k i * γ)) := by
    simp only [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr (mul_pos (hk i) hγ)),
      one_div]
  have hbound :
      eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ)) ∞ (sigma (D i)) ≤
        ENNReal.ofReal (2 / (k i * γ)) * eLpNorm φ ∞ (sigma Ω) := by
    calc
      eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ)) ∞ (sigma (D i))
          = ‖(k i * γ)⁻¹‖ₑ * eLpNorm f ∞ (sigma (D i)) := hscale
      _ ≤ ENNReal.ofReal (1 / (k i * γ)) *
          (eLpNorm φ ∞ (sigma Ω) + eLpNorm φ ∞ (sigma Ω)) :=
        mul_le_mul hcoef.le hsub (by positivity) (by positivity)
      _ = ENNReal.ofReal (2 / (k i * γ)) * eLpNorm φ ∞ (sigma Ω) := by
        have hfactor : ENNReal.ofReal (1 / (k i * γ)) * 2 =
            ENNReal.ofReal (2 / (k i * γ)) := by
          calc
            ENNReal.ofReal (1 / (k i * γ)) * 2 =
                ENNReal.ofReal (1 / (k i * γ)) * ENNReal.ofReal 2 := by norm_num
            _ = ENNReal.ofReal ((1 / (k i * γ)) * 2) := by
              rw [ENNReal.ofReal_mul (one_div_nonneg.mpr (mul_nonneg (hk i).le hγ.le))]
            _ = ENNReal.ofReal (2 / (k i * γ)) := by congr 1 <;> ring
        rw [← two_mul, ← mul_assoc, hfactor]
  exact hbound

end PaperFormalization.Internal

end
