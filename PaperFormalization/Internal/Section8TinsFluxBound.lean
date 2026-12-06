module

public import PaperFormalization.Internal.Section2RegHelpersTraceContraction
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import PaperFormalization.Internal.Section8TinsFluxBasic
public import PaperFormalization.Frozen.PiecewiseH1Subspace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Positivity

/-! # Section 8, inclusion estimate: `L^∞` bound of the variable flux

Given the `L^∞` bounds `‖u₊‖∞, ‖u₋‖∞ ≤ ‖φ‖∞` (the `L∞` statement), the flux `(T⁺u − T⁻u)/(kᵢ γᵢ)` has
`L^∞(∂Dᵢ)` norm at most `2/(kᵢ γ₀) ‖φ‖∞`. -/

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

theorem section8_tins_flux_linf
    (n : ℕ) (hn : 2 ≤ n) (Ω : O n) (D : Fin 2 → O n)
    (hΩb : Bornology.IsBounded (Ω : Set (E n)))
    (hΩL : Geometry.has_lipschitz_boundary Ω)
    (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hDin : ∀ i, (D i : Set (E n)) ⊆ Ω)
    (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (E n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (E n)), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (E n)),
      ∀ y ∈ (D 1 : Set (E n)), ε ≤ dist x y)
    (γ : Fin 2 → E n → ℝ)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (hγlow : ∀ i, ∀ x ∈ frontier (D i : Set (E n)), γ₀ ≤ γ i x)
    (hγc : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (E n))))
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 (sigma Ω))
    (u : ↥(piecewise_h1_subspace Ω (D 0) (D 1))) :
  let U : O n := ⟨(Ω : Set (E n)) \ closure ((D 0 : Set (E n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let V : O n := D 0 ⊔ D 1
  eLpNorm u.val.fst.fst ∞ (volume.restrict U) ≤ eLpNorm φ ∞ (sigma Ω) →
  eLpNorm u.val.snd.fst ∞ (volume.restrict V) ≤ eLpNorm φ ∞ (sigma Ω) →
  let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let up : ↥(h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let Tp := boundary_trace n hn U geom.1.1 geom.1.2
  let Tm := boundary_trace n hn V geom.2.1 geom.2.2
  ∀ i : Fin 2,
    eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ i x)) ∞ (sigma (D i)) ≤
      ENNReal.ofReal (2 / (k i * γ₀)) * eLpNorm φ ∞ (sigma Ω) := by
  intro U V hU hV geom up um Tp Tm i
  have hMeasures := section2_boundary_measure_le n Ω D hΩb hΩL hDL hDin hclear hgap
  have hTpAll := section2_trace_linf_contraction n hn U geom.1.1 geom.1.2 up
  have hTmAll := section2_trace_linf_contraction n hn V geom.2.1 geom.2.2 um
  have hμDU := (hMeasures.2 i).1
  have hμDV := (hMeasures.2 i).2
  have hTp : eLpNorm (fun x => Tp up x) ∞ (sigma (D i)) ≤ eLpNorm φ ∞ (sigma Ω) := by
    have hmono := eLpNorm_mono_measure (p := ∞) (fun x => Tp up x) hμDU
    exact hmono.trans (hTpAll.trans hU)
  have hTm : eLpNorm (fun x => Tm um x) ∞ (sigma (D i)) ≤ eLpNorm φ ∞ (sigma Ω) := by
    have hmono := eLpNorm_mono_measure (p := ∞) (fun x => Tm um x) hμDV
    exact hmono.trans (hTmAll.trans hV)
  let f : E n → ℝ := fun x => Tp up x - Tm um x
  have hsub : eLpNorm f ∞ (sigma (D i)) ≤
      eLpNorm φ ∞ (sigma Ω) + eLpNorm φ ∞ (sigma Ω) := by
    simpa only [f, Pi.sub_def] using
      (eLpNorm_sub_le (p := ∞) (μ := sigma (D i)) (by norm_num)).trans (add_le_add hTp hTm)
  have hf : AEStronglyMeasurable f (sigma (D i)) :=
    ((Lp.memLp (Tp up)).mono_measure hμDU).aestronglyMeasurable.sub
      ((Lp.memLp (Tm um)).mono_measure hμDV).aestronglyMeasurable
  have hflux := section8_tins_flux_eLpNorm_top (frontier (D i : Set (E n)))
    isClosed_frontier.measurableSet f (γ i) (k i) γ₀ _ (hk i) hγ₀ (hγlow i) (hγc i) hf
  have hcoef : ENNReal.ofReal ((k i * γ₀)⁻¹) * 2 = ENNReal.ofReal (2 / (k i * γ₀)) := by
    calc
      ENNReal.ofReal ((k i * γ₀)⁻¹) * 2 =
          ENNReal.ofReal ((k i * γ₀)⁻¹) * ENNReal.ofReal 2 := by norm_num
      _ = ENNReal.ofReal ((k i * γ₀)⁻¹ * 2) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (hk i).le hγ₀.le))]
      _ = ENNReal.ofReal (2 / (k i * γ₀)) := by congr 1; rw [div_eq_mul_inv, mul_comm]
  calc
    eLpNorm (fun x => (Tp up x - Tm um x) / (k i * γ i x)) ∞ (sigma (D i))
        ≤ ENNReal.ofReal ((k i * γ₀)⁻¹) * eLpNorm f ∞ (sigma (D i)) := hflux
    _ ≤ ENNReal.ofReal ((k i * γ₀)⁻¹) * (eLpNorm φ ∞ (sigma Ω) + eLpNorm φ ∞ (sigma Ω)) :=
      by gcongr
    _ = ENNReal.ofReal (2 / (k i * γ₀)) * eLpNorm φ ∞ (sigma Ω) := by
      rw [← two_mul, ← mul_assoc, hcoef]

end PaperFormalization.Internal

end
