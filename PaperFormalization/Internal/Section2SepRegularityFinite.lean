module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperFormalization.Internal.Section2SepRegularityCover
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.GT836ConormalCoverGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated regularity: the core for one Robin solution

Gluing of the patch cover (`gt836_v10_glue`, gluing of representatives) at scale `ρ/8` in the finite
case; the case `‖φ‖∞ = ⊤` with the glued interior representative (`section2_sep_holder_c1_rep`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section Robin

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : ℝ} {hγ : 0 < γ} {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- The finite-data case of the core: glue the patch cover (`gt836_v10_glue`). -/
theorem section2_sep_reg_core_finite
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hT1 : section2SepRegLocalTraceProp) (β : ℝ≥0) (hβ : 0 < β)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (hγ₀γ : γ₀ ≤ γ)
    (r rc M ρ : ℝ) (hr : 0 < r) (hrcr : rc ≤ r / 4) (hρ : 0 < ρ)
    (hρdef : ρ = rc / (8 * (M + 1))) (hρr : ρ ≤ r / 4)
    (C₀ CT CV C₂ K : ℝ) (hC₀ : 0 ≤ C₀) (hCT : 0 ≤ CT) (hCV : 0 ≤ CV) (hC₂ : 0 ≤ C₂)
    (hK1 : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) ≤ K) (hK2 : C₂ ≤ K)
    (hV : section2SepRegV10Prop n β rc M CV) (hI : section2SepV12Prop n β (ρ / 8) C₂)
    (i : Fin 2) (x₀ : 𝔼 n) (hball : Metric.ball x₀ (4 * r) ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (𝔼 n))))
    (hchar : section2_c1beta_boundary_character β rc M (D i))
    (hS0 : ∀ (z : EuclideanSpace ℝ (Fin n)), z ∈ frontier (D i : Set (𝔼 n)) →
      Metric.ball z (4 * (r / 2)) ⊆ (Ω : Set (𝔼 n)) →
      (∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * (r / 2))) (closure (D l : Set (𝔼 n)))) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) ∧
        v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2))] (u.val.fst.fst : 𝔼 n → ℝ) ∧
        section3HolderNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) v ≤
          ENNReal.ofReal C₀ * eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))))
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (vm : 𝔼 n → ℝ)
    (hvmae : vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ))
    (hvmc : ContinuousOn vm (closure (D i : Set (𝔼 n))))
    (hvmH : section3HolderSeminorm β (D i : Set (𝔼 n)) vm ≤ ENNReal.ofReal (CT / k i * Φ)) :
    ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ⟨v, hv⟩ ≤
        ENNReal.ofReal ((3 + 2 / (ρ / 8) ^ (β : ℝ)) * K * (1 + 1 / k i)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier (Ω : Set (𝔼 n)))) := by
  have hki : 0 < k i := hk i
  have hs₀ : 0 < ρ / 8 := by linarith
  have hc3 : 0 < 3 + 2 / (ρ / 8) ^ (β : ℝ) := by positivity
  have hK0 : 0 ≤ K := hC₂.trans hK2
  have hCk : 0 ≤ (3 + 2 / (ρ / 8) ^ (β : ℝ)) * K * (1 + 1 / k i) := by positivity
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := gt836_v10_glue β hβ
    (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball x₀ r)
    (hUo.inter Metric.isOpen_ball) (u.val.fst.fst : 𝔼 n → ℝ) (ρ / 8) hs₀
    (ENNReal.ofReal (K * (1 + 1 / k i) * Φ))
    (section2_sep_reg_core_patch hsol hΩc hDc hT1 β hβ γ₀ hγ₀ hγ₀γ r rc M ρ hr hrcr hρ hρdef
      hρr C₀ CT CV C₂ K hC₀ hCT hCV hC₂ hK1 hK2 hV hI i x₀ hball hdisj hchar hS0 Φ hΦ0 hΦ vm
      hvmae hvmc hvmH)
  refine ⟨v, hv, hvC, hvae, hvb.trans (le_of_eq ?_)⟩
  rw [hΦ, ← ENNReal.ofReal_mul hc3.le, ← ENNReal.ofReal_mul hCk]
  congr 1
  ring

/-- The core for one Robin solution: the case `‖φ‖∞ = ⊤` (glued interior representative) and
the finite case (`section2_sep_reg_core_finite`), from the separated Hölder estimate at `r/2` and the interior representative. -/
theorem section2_sep_reg_core_sol (hGT : GT836V12.gt836_variable_statement)
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hT1 : section2SepRegLocalTraceProp) (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (hγ₀γ : γ₀ ≤ γ)
    (r rc M ρ : ℝ) (hr : 0 < r) (hrcr : rc ≤ r / 4) (hρ : 0 < ρ)
    (hρdef : ρ = rc / (8 * (M + 1))) (hρr : ρ ≤ r / 4)
    (C₀ CT CV C₂ K : ℝ) (hC₀ : 0 ≤ C₀) (hCT : 0 ≤ CT) (hCV : 0 ≤ CV) (hC₂ : 0 ≤ C₂)
    (hK1 : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) ≤ K) (hK2 : C₂ ≤ K) (hK0 : 0 < K)
    (hV : section2SepRegV10Prop n β rc M CV) (hI : section2SepV12Prop n β (ρ / 8) C₂)
    (i : Fin 2) (x₀ : 𝔼 n) (hball : Metric.ball x₀ (4 * r) ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (𝔼 n))))
    (hchar : section2_c1beta_boundary_character β rc M (D i))
    (hS0 : ∀ (z : EuclideanSpace ℝ (Fin n)), z ∈ frontier (D i : Set (𝔼 n)) →
      Metric.ball z (4 * (r / 2)) ⊆ (Ω : Set (𝔼 n)) →
      (∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * (r / 2))) (closure (D l : Set (𝔼 n)))) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) ∧
        v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2))] (u.val.fst.fst : 𝔼 n → ℝ) ∧
        section3HolderNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) v ≤
          ENNReal.ofReal C₀ * eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))))
    (hTin : ∃ (vm : EuclideanSpace ℝ (Fin n) → ℝ),
      vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ) ∧
      ∀ j : Fin 2, ContinuousOn vm (closure (D j : Set (𝔼 n))) ∧
        section3HolderSeminorm β (D j : Set (𝔼 n)) vm ≤
          ENNReal.ofReal (CT / k j) * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
              (frontier (Ω : Set (𝔼 n))))) :
    ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ⟨v, hv⟩ ≤
        ENNReal.ofReal ((3 + 2 / (ρ / 8) ^ (β : ℝ)) * K * (1 + 1 / k i)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier (Ω : Set (𝔼 n)))) := by
  have hki : 0 < k i := hk i
  have hCk : 0 < (3 + 2 / (ρ / 8) ^ (β : ℝ)) * K * (1 + 1 / k i) := by positivity
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  by_cases hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ⊤
  · obtain ⟨w, hwC, hwae⟩ := section2_sep_holder_c1_rep hGT β hβ hβ1 hsol
    refine ⟨w, fun x hx => (hwC.differentiableOn one_ne_zero x hx.1).differentiableAt
      (hUo.mem_nhds hx.1), hwC.mono Set.inter_subset_left,
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwae, ?_⟩
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCk).ne']
    exact le_top
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal = Φ := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦdef ▸ ENNReal.toReal_nonneg
  have hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := by
    rw [← hΦdef, ENNReal.ofReal_toReal hfin]
  obtain ⟨vm, hvmae, hvm⟩ := hTin
  have hvmH : section3HolderSeminorm β (D i : Set (𝔼 n)) vm ≤ ENNReal.ofReal (CT / k i * Φ) :=
    (hvm i).2.trans_eq (section2_sep_reg_ofReal_mul (div_nonneg hCT hki.le) hΦ)
  exact section2_sep_reg_core_finite hsol hΩc hDc hT1 β hβ γ₀ hγ₀ hγ₀γ r rc M ρ hr hrcr hρ
    hρdef hρr C₀ CT CV C₂ K hC₀ hCT hCV hC₂ hK1 hK2 hV hI i x₀ hball hdisj hchar hS0 Φ hΦ0 hΦ
    vm hvmae (hvm i).1 hvmH

end Robin

/-- `D = B + c` gives the rotation-form placement of the inclusion with the identity rotation. -/
theorem section2_sep_reg_placement_refl {n : ℕ} {B D : Set (𝔼 n)} {c : 𝔼 n}
    (h : D = (fun x => x + c) '' B) :
    D = (fun x => LinearIsometryEquiv.refl ℝ (𝔼 n) x + c) '' B := by
  rw [h]
  rfl

end PaperFormalization.Internal

end
