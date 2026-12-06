module

public import PaperFormalization.Internal.Section7MainProjStatements2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: bounded strongly measurable representatives of the forcing

The weak reduced equation only sees `F, G` a.e. on `B₁`: replace them by strongly measurable versions
that satisfy the (FG_bound_2) bounds everywhere on `B₁` (off the good set: `F′ = 0`, `G′ = −γ⁻¹⟪s,t⟫`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The weak reduced equation is invariant under a.e. changes of `F, G` on the domain. -/
theorem section7_proj_reduced_congr {d : ℕ} (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (u : ↥(Sobolev.h1_subspace B))
    (F F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (G G' : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : F =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] F')
    (hG : G =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] G')
    (h : section5_is_reduced_solution B ε μ γ hε hμ hγ u F G) :
    section5_is_reduced_solution B ε μ γ hε hμ hγ u F' G' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.congr hF, h2.congr hG, ?_⟩
  intro ψ hψ hψc hψs
  obtain ⟨i1, i2, i3, i4, hid⟩ := h3 ψ hψ hψc hψs
  have eF : (fun t => (fderiv ℝ ψ t) (F t)) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => (fderiv ℝ ψ t) (F' t)) := by
    filter_upwards [hF] with t ht
    rw [ht]
  have eG : (fun t => G t * ψ t) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => G' t * ψ t) := by
    filter_upwards [hG] with t ht
    rw [ht]
  refine ⟨i1, i2.congr eF, i3, i4.congr eG, ?_⟩
  have e1 : (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F' t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
        ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))) := by
    apply integral_congr_ae
    filter_upwards [hF] with t ht
    rw [ht]
  have e2 : (∫ t, (2 * γ⁻¹ * u.val.fst t + G' t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t
        ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))) := by
    apply integral_congr_ae
    filter_upwards [hG] with t ht
    rw [ht]
  rw [e1, e2]
  exact hid

theorem section7_proj_modify : t7_proj_modify_statement := by
  intro n hn ε γ C β hε hγ s vb F G hred hC hFG
  have hF1 : LocallyIntegrableOn F (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) volume :=
    hred.1
  have hG1 : LocallyIntegrableOn G (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) volume :=
    hred.2.1
  obtain ⟨F₀, hF₀, hFF₀⟩ := hF1.aestronglyMeasurable
  obtain ⟨G₀, hG₀, hGG₀⟩ := hG1.aestronglyMeasurable
  let S : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    {t | ‖F₀ t‖ ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) ∧
      |G₀ t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β)}
  have hnm : Measurable (fun t : EuclideanSpace ℝ (Fin (n - 1)) => ‖t‖) := continuous_norm.measurable
  have hm1 : Measurable (fun t : EuclideanSpace ℝ (Fin (n - 1)) => C * ‖t‖ * (ε + ‖t‖ ^ 2)) :=
    (measurable_const.mul hnm).mul (measurable_const.add (hnm.pow_const 2))
  have hm2 : Measurable (fun t : EuclideanSpace ℝ (Fin (n - 1)) => |G₀ t + γ⁻¹ * inner ℝ s t|) :=
    continuous_abs.measurable.comp (hG₀.measurable.add (measurable_const.mul
      (Measurable.inner measurable_const measurable_id)))
  have hm3 : Measurable (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β)) :=
    (measurable_const.mul (measurable_const.add (hnm.pow_const 2))).add
      (measurable_const.mul (hnm.pow_const _))
  have hS : MeasurableSet S :=
    (measurableSet_le hF₀.measurable.norm hm1).inter (measurableSet_le hm2 hm3)
  let lin : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => -(γ⁻¹ * inner ℝ s t)
  have hlin : StronglyMeasurable lin :=
    (Measurable.inner measurable_const measurable_id).const_mul _ |>.neg |>.stronglyMeasurable
  refine ⟨S.indicator F₀, S.piecewise G₀ lin, hF₀.indicator hS, hG₀.piecewise hS hlin, ?_, ?_⟩
  · have hgood : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
        F t = F₀ t ∧ G t = G₀ t ∧ t ∈ S := by
      filter_upwards [hFF₀, hGG₀, hFG] with t h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      change ‖F₀ t‖ ≤ _ ∧ |G₀ t + γ⁻¹ * inner ℝ s t| ≤ _
      rw [← h1, ← h2]
      exact h3
    refine section7_proj_reduced_congr _ ε 1 γ hε zero_lt_one hγ vb F _ G _ ?_ ?_ hred
    · filter_upwards [hgood] with t ht
      rw [indicator_of_mem ht.2.2, ht.1]
    · filter_upwards [hgood] with t ht
      rw [piecewise_eq_of_mem _ _ _ ht.2.2, ht.2.1]
  · intro t _
    have hb1 : 0 ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) := by positivity
    have hb2 : 0 ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β) := by
      have : 0 ≤ ‖t‖ ^ (1 + β) := Real.rpow_nonneg (norm_nonneg _) _
      positivity
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS, piecewise_eq_of_mem _ _ _ htS]
      exact htS
    · rw [indicator_of_notMem htS, piecewise_eq_of_notMem _ _ _ htS, norm_zero]
      refine ⟨hb1, ?_⟩
      simp only [lin, neg_add_cancel, abs_zero]
      exact hb2

end PaperFormalization.Internal

end
