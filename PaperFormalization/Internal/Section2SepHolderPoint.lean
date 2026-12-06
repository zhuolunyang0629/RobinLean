module

public import PaperFormalization.Internal.Section2SepHolderPatch
public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.GT836ConormalCoverInterior
import PaperFormalization.Internal.Section2LinfBound
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2SepHolderTransfer
import Mathlib.Tactic.Linarith

/-! # Separated local Hölder estimate: pointwise bounds near and far from an inclusion

`section2_sep_holder_near`: a boundary patch (`section2SepPatchProp`) at a frontier point bounds any `C¹`
representative of `u₊` on `U ∩ B(z, t)`. `section2_sep_holder_far`: the interior estimate (`section2SepV12Prop`, the
form of `gt836_v10_interior`) on a ball `B(x, 2ρ) ⊆ U` bounds it on `B(x, ρ)`; the plus phase is
weakly harmonic there and `‖u₊‖∞ ≤ ‖φ‖∞` (the L∞ bound). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The interior estimate on balls in the form of `gt836_v10_interior` (the part after its constant). -/
@[expose] def section2SepV12Prop (n : ℕ) (β : ℝ≥0) (ρ C : ℝ) : Prop :=
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (a c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    Metric.ball c (2 * ρ) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball a r →
      (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
          ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ Metric.ball c ρ, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (Metric.ball c ρ) ∧
      v =ᵐ[volume.restrict (Metric.ball c ρ)] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section2C1BetaNorm β (Metric.ball c ρ) ⟨v, hv⟩ ≤
        ENNReal.ofReal C * eLpNorm u.val.fst ∞
          (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r))

/-- The interior estimate (`gt836_v10_interior`) with its constant chosen first. -/
theorem section2_sep_holder_v12 (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ section2SepV12Prop n β ρ C :=
  gt836_v10_interior hGT n hn β hβ0 hβ1 ρ hρ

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

/-- Far from the inclusions: the interior estimate on a ball inside `U` bounds any `C¹` representative there. -/
theorem section2_sep_holder_far
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (ρ CV : ℝ) (hρ : 0 < ρ) (hCV : 0 < CV)
    (hV : section2SepV12Prop n β ρ CV)
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (w : 𝔼 n → ℝ)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (x : 𝔼 n)
    (hxU : Metric.ball x (2 * ρ) ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :
    (∀ y ∈ Metric.ball x ρ, |w y| ≤ CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) ∧
      ∀ y ∈ Metric.ball x ρ, ∀ y' ∈ Metric.ball x ρ,
        |w y - w y'| ≤ CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal *
          (2 * ρ) ^ (1 - (β : ℝ)) * dist y y' ^ (β : ℝ) := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
    hΩc hDc γ hγ k hk φ u hsol
  have hsub : Metric.ball x (2 * ρ) ⊆ ((⟨_, hUo⟩ : 𝒪 n) : Set (𝔼 n)) ∩ Metric.ball x (2 * ρ) :=
    Set.subset_inter hxU le_rfl
  obtain ⟨wx, hwxd, hwxC, hwxae, hwxb⟩ := hV ⟨_, hUo⟩ ⟨u.val.fst, u.property.1⟩ (fun _ => 0)
    x x (2 * ρ) hsub
    (fun ψ hψ hψc hψs => section2_sep_holder_harmonic hsol x (2 * ρ) hxU ψ hψ hψc hψs)
  have hb : section2C1BetaNorm β (Metric.ball x ρ) ⟨wx, hwxd⟩ ≤
      ENNReal.ofReal (CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) := by
    refine hwxb.trans (le_of_le_of_eq (mul_le_mul' le_rfl ?_)
      (section2_sep_holder_ofReal_mul_toReal hCV.le hfin))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hlinf.1
  have hsubU : Metric.ball x ρ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) :=
    (Metric.ball_subset_ball (by linarith)).trans hxU
  exact section2_sep_holder_transfer_ball β hβ0 hβ1 x ρ _
    (mul_nonneg hCV.le ENNReal.toReal_nonneg) w wx _ (hwC.continuousOn.mono hsubU) hwxd
    hwxC.continuousOn (ae_restrict_of_ae_restrict_of_subset hsubU hwae) hwxae hb

/-- Near an inclusion: a boundary patch at a frontier point bounds any `C¹` representative there. -/
theorem section2_sep_holder_near
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (B : 𝒪 n) (i : Fin 2) (c : 𝔼 n)
    (hpl : (D i : Set (𝔼 n)) = (fun x => x + c) '' (B : Set (𝔼 n))) (t C : ℝ) (hC : 0 < C)
    (hP : section2SepPatchProp n hn β B t C)
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (w : 𝔼 n → ℝ)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (z : 𝔼 n) (hz : z ∈ frontier (D i : Set (𝔼 n)))
    (hzΩ : Metric.ball z (4 * t) ⊆ (Ω : Set (𝔼 n)))
    (hzd : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z (4 * t)) (closure (D l : Set (𝔼 n)))) :
    (∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
        |w y| ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal)) ∧
      ∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
      ∀ y' ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
        |w y - w y'| ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) * dist y y' ^ (β : ℝ) := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  obtain ⟨v, hvae, hvc, hvb⟩ := hP Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u hsol hΩc hDc
    hfin i c z hpl hz hzΩ hzd
  have hM : 0 ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) :=
    mul_nonneg hC.le (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (div_nonneg zero_le_two hγ.le) ENNReal.toReal_nonneg))
  exact section2_sep_holder_transfer β _ (hUo.inter Metric.isOpen_ball) w v _
    (hwC.continuousOn.mono Set.inter_subset_left) hvc
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwae) hvae _ hM hvb

end Robin

end PaperFormalization.Internal

end
