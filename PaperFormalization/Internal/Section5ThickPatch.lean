module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Internal.Section2SepHolderRobin
public import PaperFormalization.Internal.Section2SepHolderTransfer
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.GT836ConormalCoverGlue
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Thick regime: pointwise gradient bounds from the two kinds of patches

An open `C¹,β` patch whose norm is `≤ C·e` bounds the derivative of every `C¹` representative of
the same function at each point of the patch by `C·e` (the two representatives agree on the open
patch, `Measure.eqOn_open_of_ae_eq`). Near an inclusion the patch is the output of the separated local regularity estimate; far from the
inclusions it is the interior patch of GT 8.36 on `B(x, ρ)` (`B(x, 2ρ) ⊆ U`), where the plus phase is
weakly harmonic (`section2_sep_holder_harmonic`) and `‖u₊‖∞ ≤ ‖φ‖∞`
(`section2_linf_bound_of_robin_solution`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- An open `C¹,β` patch bounds the derivative of any `C¹` representative at its points. -/
theorem section5_thick_deriv_of_patch {n : ℕ} (β : ℝ≥0) (W O : Set (𝔼 n)) (hO : IsOpen O)
    (hOW : O ⊆ W) (f w : 𝔼 n → ℝ) (hwC : ContDiffOn ℝ 1 w W)
    (hwae : w =ᵐ[volume.restrict W] f) (C : ℝ) (hC : 0 ≤ C) (e : ℝ≥0∞) (he : e ≠ ⊤)
    (hpatch : ∃ (v : 𝔼 n → ℝ) (hv : ∀ z ∈ O, DifferentiableAt ℝ v z),
      ContDiffOn ℝ 1 v O ∧ v =ᵐ[volume.restrict O] f ∧
      section2C1BetaNorm β O ⟨v, hv⟩ ≤ ENNReal.ofReal C * e)
    (x : 𝔼 n) (hx : x ∈ O) :
    ‖fderiv ℝ w x‖ ≤ C * e.toReal := by
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := hpatch
  rw [section2_sep_holder_ofReal_mul_toReal hC he] at hvb
  have h1 : w =ᵐ[volume.restrict O] f := ae_restrict_of_ae_restrict_of_subset hOW hwae
  have heq : Set.EqOn w v O := Measure.eqOn_open_of_ae_eq (h1.trans hvae.symm) hO
    (hwC.mono hOW).continuousOn hvC.continuousOn
  have hfd : fderiv ℝ w x = fderiv ℝ v x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) heq)
  rw [hfd]
  exact (gt836_v10_norm_le_bounds (mul_nonneg hC ENNReal.toReal_nonneg) hvb).2.1 x hx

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

/-- Far regime: the interior estimate on `B(x, 2ρ) ⊆ U` bounds the derivative of any `C¹` representative of `u₊`
at `x` by `C_V ‖φ‖∞`. -/
theorem section5_thick_far_bound
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (ρ CV : ℝ) (hρ : 0 < ρ) (hCV : 0 < CV) (hV : section2SepV12Prop n β ρ CV)
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (w : 𝔼 n → ℝ)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (x : 𝔼 n)
    (hxU : Metric.ball x (2 * ρ) ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :
    ‖fderiv ℝ w x‖ ≤ CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
    hΩc hDc γ hγ k hk φ u hsol
  have hsub : Metric.ball x (2 * ρ) ⊆ ((⟨_, hUo⟩ : 𝒪 n) : Set (𝔼 n)) ∩ Metric.ball x (2 * ρ) :=
    Set.subset_inter hxU le_rfl
  have hVx := hV ⟨_, hUo⟩ ⟨u.val.fst, u.property.1⟩ (fun _ => 0) x x (2 * ρ) hsub
    (fun ψ hψ hψc hψs => section2_sep_holder_harmonic hsol x (2 * ρ) hxU ψ hψ hψc hψs)
  have hle : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
      (volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x (2 * ρ))) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hlinf.1
  refine section5_thick_deriv_of_patch β _ (Metric.ball x ρ) Metric.isOpen_ball
    ((Metric.ball_subset_ball (by linarith)).trans hxU) _ w hwC hwae CV hCV.le _ hfin ?_ x
    (Metric.mem_ball_self hρ)
  obtain ⟨wx, hwxd, hwxC, hwxae, hwxb⟩ := hVx
  exact ⟨wx, hwxd, hwxC, hwxae, hwxb.trans (mul_le_mul' le_rfl hle)⟩

end Robin

end PaperFormalization.Internal

end
