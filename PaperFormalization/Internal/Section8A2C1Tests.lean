module

public import PaperFormalization.Internal.Section8StatementsLocal
public import PaperFormalization.Internal.Section3RobinC1Tests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 8, the vertical bound: C¹ tests and weak harmonicity for the variable local Robin solution

`section8_a2v_c1_tests`: the weak identity of `A52.s8LocalSol` extends to compactly supported C¹ tests vanishing
on a collar of the lateral wall (a copy of `section3_robin_c1_tests`, with the hypothesis `s8LocalSol` as a binder). `section8_a2v_weak_harmonic`: the variable local solution
is weakly harmonic in the gap (copy of `section5_vd_weak_harmonic`; the face terms vanish for tests supported in
the gap). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

/-- The weak identity of `s8LocalSol` for compactly supported C¹ tests vanishing on a collar of the wall
(the shape of `section3_robin_c1_tests_statement`). -/
@[expose] def section8_a2v_c1_tests_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
    let T := Section2.boundary_trace n hn W hb hl
    let faceMeasure := fun i : Fin 2 =>
      (Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩
            frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∃ η : ℝ, 0 < η ∧
        ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0) →
      Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i : Fin 2, Integrable
        (fun x => (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)) (faceMeasure i)) ∧
      (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)
        ∂faceMeasure i = 0

/-- Proof of `section8_a2v_c1_tests_statement` (`s8_nf_c1_tests` proof). -/
theorem section8_a2v_c1_tests : section8_a2v_c1_tests_statement := by
  intro n hn W hb hl a Q ε R Γ h g u hsol T faceMeasure ψ hψ hψc hcollar
  obtain ⟨η, hη, hψη⟩ := hcollar
  set U : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖(Q (x - a)).fst‖ < R}
  have hUo : IsOpen U := isOpen_lt
    (continuous_norm.comp ((WithLp.continuous_fst 2 _ _).comp
      (Q.continuous.comp (continuous_id.sub continuous_const)))) continuous_const
  have hKU : tsupport ψ ⊆ U := section3_robin_c1_tests_tsupport_subset a Q hη hψη
  obtain ⟨δ, hδ, hδU⟩ := hψc.isCompact.exists_cthickening_subset_open hUo hKU
  have hLc : IsCompact (Metric.cthickening (δ / 2) (tsupport ψ)) :=
    hψc.isCompact.cthickening
  have hLU : Metric.cthickening (δ / 2) (tsupport ψ) ⊆ U :=
    (Metric.cthickening_mono (half_le_self hδ.le) _).trans hδU
  obtain ⟨φ, hφs, -, hφU, hφone, -, -⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := ⟨U, hUo⟩) hLc hLU
  have hφL : ∀ x ∈ Metric.cthickening (δ / 2) (tsupport ψ), φ x = 1 :=
    fun x hx => hφone.self_of_nhdsSet hx
  obtain ⟨F, hF, hFlim, hDlim⟩ := section5_a01_gt811_exists_smooth_approx
    (Metric.isOpen_thickening (δ := δ / 2) (E := tsupport ψ)) hψ hψc
    (Metric.self_subset_thickening (half_pos hδ) _)
  have hFL (k : ℕ) : tsupport (F k) ⊆ Metric.cthickening (δ / 2) (tsupport ψ) :=
    (hF k).2.2.trans (Metric.thickening_subset_cthickening _ _)
  have hwall : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, tsupport f ⊆ U →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → f x = 0 := by
    intro f hf x hx
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hlt : ‖(Q (x - a)).fst‖ < R := hf hmem
    linarith
  have hφsol := hsol φ hφs (hwall φ hφU)
  have hFsol := fun k => hsol (F k) (hF k).1 (hwall (F k) ((hFL k).trans hLU))
  have : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hV : Integrable (fun x => u.val.snd x)
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp u.val.snd).integrable one_le_two
  have hface := fun i : Fin 2 =>
    section3_robin_c1_tests_face_limit
      (f := fun x => (Γ i (Q (x - a)).fst)⁻¹ * (T u x - g i (Q (x - a)).fst))
      ((hφsol.2.1 i).congr (ae_of_all _ fun x => (mul_assoc _ _ _).symm)) hφL hψ.continuous hψc
      ((subset_tsupport ψ).trans (Metric.self_subset_cthickening _))
      (fun k => (hF k).1.continuous) (fun k => (subset_tsupport _).trans (hFL k)) hFlim
  refine ⟨section5_a01_gt811_integrable_fderiv_apply hψ hψc hV,
    fun i => (hface i).1.congr (ae_of_all _ fun x => mul_assoc _ _ _), ?_⟩
  have hvol := section3_robin_c1_tests_volume_limit hV hψ hψc (fun k => (hF k).1) hDlim
  have hsum := hvol.add (tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => (hface i).2)
  have hzero : ∀ k : ℕ, (∫ x, (fderiv ℝ (F k) x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ x, (Γ i (Q (x - a)).fst)⁻¹ *
        (T u x - g i (Q (x - a)).fst) * F k x ∂faceMeasure i = 0 := fun k =>
    Eq.trans (congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _))) (hFsol k).2.2
  have hlim := tendsto_nhds_unique (hsum.congr hzero) tendsto_const_nhds
  refine Eq.trans ?_ hlim
  exact congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (ae_of_all _ fun x => (mul_assoc _ _ _).symm))

/-- The variable local Robin solution is weakly harmonic in the gap (C¹ tests). -/
theorem section8_a2v_weak_harmonic {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {u : ↥(Sobolev.h1_subspace W)}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (hsol : s8LocalSol n hn W hb hl a Q ε R Γ h g u) :
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
      ∫ x, fderiv ℝ ψ x (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  intro ψ hψ hc hs
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hcollar : ∃ η : ℝ, 0 < η ∧
      ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0 := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hc.exists_isMaxOn hne hT.norm.continuousOn
      have hx₀R : ‖(Q (x₀ - a)).fst‖ < R := by
        have := hs hx₀
        rw [hW] at this
        exact this.2.1
      refine ⟨(R - ‖(Q (x₀ - a)).fst‖) / 2, by linarith, fun x hx => ?_⟩
      by_contra hψx
      have hxs : x ∈ tsupport ψ := subset_tsupport _ hψx
      have h2 : ‖(Q (x - a)).fst‖ ≤ ‖(Q (x₀ - a)).fst‖ := hmax hxs
      linarith
    · refine ⟨1, one_pos, fun x _ => ?_⟩
      by_contra hψx
      exact hne ⟨x, subset_tsupport _ hψx⟩
  obtain ⟨-, -, hid⟩ := section8_a2v_c1_tests n hn W hb hl a Q ε R Γ h g u hsol ψ hψ hc hcollar
  have hzero : ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))), ψ x = 0 := by
    intro x hx
    have hxW : x ∉ (W : Set (EuclideanSpace ℝ (Fin n))) := by
      intro hxW
      have := W.isOpen.inter_frontier_eq
      exact (Set.eq_empty_iff_forall_notMem.mp this) x ⟨hxW, hx⟩
    exact image_eq_zero_of_notMem_tsupport fun h => hxW (hs h)
  have hface : ∀ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ *
      ((Section2.boundary_trace n hn W hb hl u x - g i (Q (x - a)).fst) * ψ x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    intro i
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hzero x hx.2, mul_zero, mul_zero]
  simp only [hface, Finset.sum_const_zero, add_zero] at hid
  exact hid

end PaperFormalization.Internal

end
