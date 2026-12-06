module

public import PaperFormalization.Internal.Section2RegHelpersSeparatedExtension
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.TraceConstant
public import PaperFormalization.Internal.TraceLocality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

import Mathlib.Tactic.Ring

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open PaperFormalization.Section2
open scoped BigOperators

namespace PaperFormalization.Internal

local notation "E" => section2_a32_space
local notation "O" => section2_a32_opens
local notation "sigma" => section2_a32_surface

private theorem section2_inclusion_flux_divide {a b I J : ℝ}
    (ha : a ≠ 0) (h : a * I = b⁻¹ * J) : I = (a * b)⁻¹ * J := by
  calc
    I = a⁻¹ * (a * I) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * (b⁻¹ * J) := congrArg (fun t : ℝ => a⁻¹ * t) h
    _ = (a * b)⁻¹ * J := by rw [mul_inv_rev]; ring

private theorem section2_inclusion_flux_product (a b c : ℝ) :
    a / b * c = b⁻¹ * (a * c) := by
  rw [div_eq_mul_inv]
  ring

/-- Restrict the weak Robin identity to one separated inclusion. -/
theorem section2_inclusion_flux : ∀
    (n : ℕ) (hn : 2 ≤ n) (Ω : O n) (D : Fin 2 → O n)
    (hΩb : Bornology.IsBounded (Ω : Set (E n)))
    (hΩL : Geometry.has_lipschitz_boundary Ω)
    (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hDin : ∀ i, (D i : Set (E n)) ⊆ Ω)
    (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (E n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (E n)), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (E n)),
      ∀ y ∈ (D 1 : Set (E n)), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 (sigma Ω))
    (u : ↥(piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
  let U : O n := ⟨(Ω : Set (E n)) \ closure ((D 0 : Set (E n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let V : O n := D 0 ⊔ D 1
  let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let up : ↥(h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let Tp := boundary_trace n hn U geom.1.1 geom.1.2
  let Tm := boundary_trace n hn V geom.2.1 geom.2.2
  ∀ i : Fin 2,
    let hb : Bornology.IsBounded (D i : Set (E n)) := hΩb.subset (hDin i)
    let Ti := boundary_trace n hn (D i) hb (hDL i)
    let q : E n → ℝ := fun x => (Tp up x - Tm um x) / (k i * γ)
    ∃ ui : ↥(h1_subspace (D i)),
      (ui.val.fst : E n → ℝ) =ᵐ[volume.restrict (D i : Set (E n))] u.val.snd.fst ∧
      (ui.val.snd : E n → E n) =ᵐ[volume.restrict (D i : Set (E n))] u.val.snd.snd ∧
      (Ti ui : E n → ℝ) =ᵐ[sigma (D i)] (Tm um : E n → ℝ) ∧
      MemLp q 2 (sigma (D i)) ∧
      (∀ w : ↥(h1_subspace (D i)),
        (∫ x, inner ℝ (ui.val.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (E n))) =
          ∫ x, q x * Ti w x ∂sigma (D i)) ∧
      (∫ x, q x ∂sigma (D i)) = 0 := by
  intro n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u hsol
  dsimp only
  let U : O n := ⟨(Ω : Set (E n)) \ closure ((D 0 : Set (E n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let V : O n := D 0 ⊔ D 1
  let geom := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let up : ↥(h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let Tp := boundary_trace n hn U geom.1.1 geom.1.2
  let Tm := boundary_trace n hn V geom.2.1 geom.2.2
  dsimp only [is_robin_solution] at hsol
  let hb : ∀ i, Bornology.IsBounded (D i : Set (E n)) := fun i => hΩb.subset (hDin i)
  have hfrontU := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap
  have hfrontV : ∀ i, frontier (D i : Set (E n)) ⊆ frontier (V : Set (E n)) := by
    intro i
    simpa [V] using section2_frontier_inclusion_subset_union n Ω D hΩb hΩL hDL hDin hclear hgap i
  refine (section2_separated_h1_extension n hn D hb hDL hgap).elim fun hVb h => ?_
  refine h.elim fun hVL hExt => ?_
  have hDiV (i : Fin 2) : D i ≤ V := by
    intro x hx
    fin_cases i
    · change x ∈ (D 0 : Set (E n)) ∪ D 1
      exact Or.inl hx
    · change x ∈ (D 0 : Set (E n)) ∪ D 1
      exact Or.inr hx
  have hμDU (i : Fin 2) : sigma (D i) ≤ sigma U := by
    exact Measure.restrict_mono (hfrontU i) le_rfl
  have hμDV (i : Fin 2) : sigma (D i) ≤ sigma V := by
    exact Measure.restrict_mono (hfrontV i) le_rfl
  intro i
  let Ti := boundary_trace n hn (D i) (hb i) (hDL i)
  let q : E n → ℝ := fun x => (Tp up x - Tm um x) / (k i * γ)
  refine (exists_h1_restriction_clm (hDiV i)).elim fun R hRall => ?_
  have hR := hRall.2
  let ui := R um
  have htraceLoc := boundary_trace_ae_eq_of_le hn (hDiV i) (hb i) (hDL i)
    hVb hVL um ui (hR um).1
  have hinter : frontier (D i : Set (E n)) ∩ frontier (V : Set (E n)) =
      frontier (D i : Set (E n)) := Set.inter_eq_left.mpr (hfrontV i)
  have htraceUi : (Ti ui : E n → ℝ) =ᵐ[sigma (D i)] (Tm um : E n → ℝ) := by
    simpa only [section2_a32_surface, hinter, Ti, Tm] using htraceLoc
  have hTp : MemLp (fun x => Tp up x) 2 (sigma (D i)) :=
    (Lp.memLp (Tp up)).mono_measure (hμDU i)
  have hTm : MemLp (fun x => Tm um x) 2 (sigma (D i)) :=
    (Lp.memLp (Tm um)).mono_measure (hμDV i)
  have hjump : MemLp (fun x => Tp up x - Tm um x) 2 (sigma (D i)) := hTp.sub hTm
  have hq : MemLp q 2 (sigma (D i)) := by
    have hs := hjump.const_smul ((k i * γ)⁻¹)
    have heq : q = fun x => (k i * γ)⁻¹ • (Tp up x - Tm um x) := by
      funext x
      simp [q, div_eq_mul_inv, smul_eq_mul, mul_comm]
    rw [heq]
    exact hs
  have hfluxIdentity (w : ↥(h1_subspace (D i))) :
      (∫ x, inner ℝ (ui.val.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (E n))) =
        ∫ x, q x * Ti w x ∂sigma (D i) := by
    refine (hExt i).elim fun Z hZall => ?_
    have hZ := hZall.2
    let zw := Z w
    let A : Fin 2 → ℝ := fun j =>
      ∫ x, k j * inner ℝ (um.val.snd x) (zw.val.snd x) ∂volume.restrict (D j : Set (E n))
    let B : Fin 2 → ℝ := fun j =>
      ∫ x, (Tp up x - Tm um x) * Tm zw x ∂sigma (D j)
    have hAeq : A i = k i *
        (∫ x, inner ℝ (ui.val.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (E n))) := by
      dsimp [A]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(hZ w).2.1, (hR um).2] with x hx hr
      exact congrArg₂ (fun a b : E n => k i * inner ℝ a b) hr.symm hx
    have hBeq : B i = ∫ x, (Tp up x - Tm um x) * Ti w x ∂sigma (D i) := by
      dsimp [B]
      apply integral_congr_ae
      filter_upwards [(hZ w).2.2.1] with x hx
      exact congrArg (fun t : ℝ => (Tp up x - Tm um x) * t) hx
    have hAother (j : Fin 2) (hji : j ≠ i) : A j = 0 := by
      dsimp [A]
      apply integral_eq_zero_of_ae
      filter_upwards [((hZ w).2.2.2 j hji).2.1] with x hx
      exact (congrArg (fun t : E n => k j * inner ℝ (um.val.snd x) t) hx).trans
        (by simp only [inner_zero_right, mul_zero, Pi.zero_apply])
    have hBother (j : Fin 2) (hji : j ≠ i) : B j = 0 := by
      dsimp [B]
      apply integral_eq_zero_of_ae
      filter_upwards [((hZ w).2.2.2 j hji).2.2] with x hx
      exact (congrArg (fun t : ℝ => (Tp up x - Tm um x) * t) hx).trans (mul_zero _)
    have hD4 := hsol.2.2 zw
    change (∑ j : Fin 2, A j) - ∑ j : Fin 2, γ⁻¹ * B j = 0 at hD4
    have hsumA : (∑ j : Fin 2, A j) = A i := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji => hAother j hji)
    have hsumB : (∑ j : Fin 2, γ⁻¹ * B j) = γ⁻¹ * B i := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji =>
          (congrArg (fun t : ℝ => γ⁻¹ * t) (hBother j hji)).trans (mul_zero _))
    rw [hsumA, hsumB] at hD4
    have hbal := hAeq.symm.trans ((sub_eq_zero.mp hD4).trans
      (congrArg (fun t : ℝ => γ⁻¹ * t) hBeq))
    have hscale :
        (∫ x, inner ℝ (ui.val.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (E n))) =
          (k i * γ)⁻¹ * ∫ x, (Tp up x - Tm um x) * Ti w x ∂sigma (D i) := by
      exact section2_inclusion_flux_divide (ne_of_gt (hk i)) hbal
    have hqint : ∫ x, q x * Ti w x ∂sigma (D i) =
        (k i * γ)⁻¹ * ∫ x, (Tp up x - Tm um x) * Ti w x ∂sigma (D i) := by
      calc
        _ = ∫ x, (k i * γ)⁻¹ * ((Tp up x - Tm um x) * Ti w x) ∂sigma (D i) := by
          exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
            section2_inclusion_flux_product (Tp up x - Tm um x) (k i * γ) (Ti w x)))
        _ = _ := integral_const_mul _ _
    exact hscale.trans hqint.symm
  refine ⟨ui, (hR um).1, (hR um).2, htraceUi, hq, hfluxIdentity, ?_⟩
  refine (exists_h1_subspace_const (hb i) 1).elim fun w1 hw => ?_
  have hw1 := hw.1
  have hg1 := hw.2
  have hTiChar := (boundary_trace_characterization n hn (D i) (hb i) (hDL i) Ti).mpr rfl
  have hTi1 := boundary_trace_ae_eq_const (hb i) Ti hTiChar 1 w1 hw1
  have hzbulk :
      (∫ x, inner ℝ (ui.val.snd x) (w1.val.snd x) ∂volume.restrict (D i : Set (E n))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg1] with x hx
    simp only [Pi.zero_apply]
    exact (congrArg (fun t : E n => inner ℝ (ui.val.snd x) t) hx).trans (inner_zero_right _)
  have hright : (∫ x, q x * Ti w1 x ∂sigma (D i)) = ∫ x, q x ∂sigma (D i) := by
    apply integral_congr_ae
    filter_upwards [hTi1] with x hx
    exact (congrArg (fun t : ℝ => q x * t) hx).trans (mul_one _)
  have hconst := hfluxIdentity w1
  rw [hzbulk, hright] at hconst
  exact hconst.symm

end PaperFormalization.Internal

end
