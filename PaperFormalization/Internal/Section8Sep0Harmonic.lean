module

public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section2SepHolderPoint
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2SepHolderTransfer
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.GT836BundleRL
import PaperFormalization.Internal.GT836BundleRepresentativesGluing
import PaperFormalization.Internal.GT836ConormalCoverInterior
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.Section2PhaseBoundary
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith

/-! # Separated Hölder estimate, variable `γ`, auxiliaries: the variable Robin solution in the plus phase (copied from the auxiliaries of the variable local regularity, renamed)

Variable-`γ` analogues of `section2_sep_holder_harmonic`, `section2_sep_holder_c1_rep` and
`section2_sep_holder_far`: a variable Robin solution is weakly harmonic on balls inside `U`
(the Robin boundary terms vanish for tests supported in the ball); the far estimate uses the
`L∞` bound (`s8_linf_statement`) as a hypothesis. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section RobinVariable

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : Fin 2 → 𝔼 n → ℝ} {hγ : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), 0 < γ i x}
  {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- A variable Robin solution is weakly harmonic (smooth tests) on balls inside the plus phase. -/
theorem section8_sep0_harmonic
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (c : 𝔼 n) (ρ : ℝ)
    (hball : Metric.ball c ρ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))
    (ψ : 𝔼 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball c ρ) :
    (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) =
      ∫ x, (fun _ : 𝔼 n => (0 : ℝ)) x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict
          (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) := by
  classical
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  obtain ⟨ρ', hρ', hsub'⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψs
  obtain ⟨e, he, -⟩ := exists_linearMap_testFunction_h1_subspace U
  let Ψ : TestFunction (⊤ : 𝒪 n) ℝ ⊤ := ⟨ψ, hψ, hψc, by simp⟩
  have h1 := (he Ψ).1
  have h2 := (he Ψ).2
  have hv : ((e Ψ).val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict
      ((U : Set (𝔼 n)) \ Metric.closedBall c ρ')] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.sdiff_subset : (U : Set (𝔼 n)) \ Metric.closedBall c ρ' ⊆ U) h1,
      ae_restrict_mem (U.isOpen.measurableSet.diff measurableSet_closedBall)]
      with x hx hxm
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxm.2 (Metric.ball_subset_closedBall (hsub' h))
  have hUΩ : Metric.ball c ρ ⊆ (Ω : Set (𝔼 n)) := hball.trans Set.sdiff_subset
  have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hfΩ := section2_frontier_outer_subset n Ω D hΩb hΩL hDL hDin hclear hgap
  have hfD := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap
  have htz := GT836Bundle.rl_trace_ae_zero hn U g.1.1 g.1.2 c ρ ρ' hρ' (e Ψ) hv
  have hmono : ∀ S : Set (𝔼 n), S ⊆ (Metric.ball c ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) →
      ((boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure
        (n - 1) : Measure (𝔼 n)).restrict S] 0) := fun S hS =>
    htz.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
  have hΩtz : (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure
      (n - 1) : Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))] (fun _ => (0 : ℝ)) :=
    hmono _ fun x hx => ⟨GT836Bundle.rl_frontier_off_ball Ω c ρ hUΩ hx, hfΩ hx⟩
  have hDtz : ∀ i : Fin 2, (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (D i : Set (𝔼 n)))] (fun _ => (0 : ℝ)) := fun i =>
    hmono _ fun x hx => ⟨fun hxb => (hball hxb).2
      (closure_mono (hDsub i) (frontier_subset_closure hx)), hfD i hx⟩
  have hsum : (∑ i : Fin 2, ∫ x, (γ i x)⁻¹ *
      ((boundary_trace n hn U g.1.1 g.1.2 ⟨u.val.fst, u.property.1⟩ x -
        boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 ⟨u.val.snd, u.property.2⟩ x) *
        boundary_trace n hn U g.1.1 g.1.2 (e Ψ) x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (D i : Set (𝔼 n)))) = 0 :=
    Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (by
      filter_upwards [hDtz i] with x hx
      simp only [hx, mul_zero, Pi.zero_apply])
  have hL : (∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x)
        ∂volume.restrict (U : Set (𝔼 n))) +
      (∑ i : Fin 2, ∫ x, (γ i x)⁻¹ *
      ((boundary_trace n hn U g.1.1 g.1.2 ⟨u.val.fst, u.property.1⟩ x -
        boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 ⟨u.val.snd, u.property.2⟩ x) *
        boundary_trace n hn U g.1.1 g.1.2 (e Ψ) x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (D i : Set (𝔼 n)))) = 0 :=
    (show _ ∧ _ ∧ _ from hsol).2.1 (e Ψ) hΩtz
  rw [hsum, add_zero] at hL
  have hcongr : (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
      ∂volume.restrict (U : Set (𝔼 n))) =
      ∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x) ∂volume.restrict (U : Set (𝔼 n)) := by
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    rw [hx]
    rfl
  change (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x) ∂volume.restrict (U : Set (𝔼 n))) = _
  rw [hcongr, hL]
  simp

/-- A `C¹` representative of the plus phase of a variable Robin solution on all of `U`. -/
theorem section8_sep0_c1_rep (hGT : GT836V12.gt836_variable_statement)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u) :
    ∃ w : 𝔼 n → ℝ,
      ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∧
      w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
        (u.val.fst.fst : 𝔼 n → ℝ) := by
  classical
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  have hδ : ∀ y : ↥(U : Set (𝔼 n)), ∃ δ > 0, Metric.ball (y : 𝔼 n) δ ⊆ U :=
    fun y => Metric.isOpen_iff.1 U.isOpen y y.2
  choose δ hδ0 hδU using hδ
  have hrep : ∀ y : ↥(U : Set (𝔼 n)), ∃ v : 𝔼 n → ℝ,
      ContDiffOn ℝ 1 v (Metric.ball (y : 𝔼 n) (δ y / 2)) ∧
      v =ᵐ[volume.restrict (Metric.ball (y : 𝔼 n) (δ y / 2))] (u.val.fst.fst : 𝔼 n → ℝ) := by
    intro y
    obtain ⟨C, -, hV⟩ := gt836_v10_interior hGT n hn β hβ0 hβ1 (δ y / 2) (by linarith [hδ0 y])
    have hsub : Metric.ball (y : 𝔼 n) (2 * (δ y / 2)) ⊆
        (U : Set (𝔼 n)) ∩ Metric.ball (y : 𝔼 n) (δ y) := by
      rw [show 2 * (δ y / 2) = δ y by ring]
      exact Set.subset_inter (hδU y) le_rfl
    obtain ⟨v, -, hvC, hvae, -⟩ := hV U ⟨u.val.fst, u.property.1⟩ (fun _ => 0) y y (δ y) hsub
      (fun ψ hψ hψc hψs => section8_sep0_harmonic hsol y (δ y) (hδU y) ψ hψ hψc hψs)
    exact ⟨v, hvC, hvae⟩
  choose v hvC hvae using hrep
  obtain ⟨w, hwC, hwae, -⟩ := GT836Bundle.representatives_gluing n (↥(U : Set (𝔼 n))) U
    (fun y => ⟨Metric.ball (y : 𝔼 n) (δ y / 2), Metric.isOpen_ball⟩) (u.val.fst.fst : 𝔼 n → ℝ) v
    (fun y => (Metric.ball_subset_ball (by linarith [hδ0 y])).trans (hδU y))
    (fun x hx => ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hδ0 ⟨x, hx⟩])⟩) hvC hvae
  exact ⟨w, hwC, hwae⟩

/-- Far from the inclusions: the interior `C^{1,β}` estimate on a ball inside `U` bounds any `C¹` representative there
(`hlinf` is the `L∞` bound of the plus phase). -/
theorem section8_sep0_far
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hlinf : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict
      ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))))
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
  have hsub : Metric.ball x (2 * ρ) ⊆ ((⟨_, hUo⟩ : 𝒪 n) : Set (𝔼 n)) ∩ Metric.ball x (2 * ρ) :=
    Set.subset_inter hxU le_rfl
  obtain ⟨wx, hwxd, hwxC, hwxae, hwxb⟩ := hV ⟨_, hUo⟩ ⟨u.val.fst, u.property.1⟩ (fun _ => 0)
    x x (2 * ρ) hsub
    (fun ψ hψ hψc hψs => section8_sep0_harmonic hsol x (2 * ρ) hxU ψ hψ hψc hψs)
  have hb : section2C1BetaNorm β (Metric.ball x ρ) ⟨wx, hwxd⟩ ≤
      ENNReal.ofReal (CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) := by
    refine hwxb.trans (le_of_le_of_eq (mul_le_mul' le_rfl ?_)
      (section2_sep_holder_ofReal_mul_toReal hCV.le hfin))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hlinf
  have hsubU : Metric.ball x ρ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) :=
    (Metric.ball_subset_ball (by linarith)).trans hxU
  exact section2_sep_holder_transfer_ball β hβ0 hβ1 x ρ _
    (mul_nonneg hCV.le ENNReal.toReal_nonneg) w wx _ (hwC.continuousOn.mono hsubU) hwxd
    hwxC.continuousOn (ae_restrict_of_ae_restrict_of_subset hsubU hwae) hwxae hb

end RobinVariable

/-- A function `γ` with `|γ x - γ y| ≤ Λ * dist x y` on `S` is continuous on `S`. -/
theorem section8_sep0_continuousOn {n : ℕ} (S : Set (𝔼 n)) (γ : 𝔼 n → ℝ) (Λ : ℝ)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |γ x - γ y| ≤ Λ * dist x y) : ContinuousOn γ S := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Λ.toNNReal) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq]
  refine (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact Real.le_coe_toNNReal Λ

end PaperFormalization.Internal

end
