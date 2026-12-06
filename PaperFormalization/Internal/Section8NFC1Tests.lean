module

public import PaperFormalization.Internal.Section8NFStatements
public import PaperFormalization.Internal.Section3RobinC1Tests
import Mathlib.Tactic.Linarith

/-! # Section 8, the Neumann form identity, `C¹` tests in the variable local Robin identity

Proof of `s8_nf_c1_tests_statement`: a copy of the Section 5 `section3_robin_c1_tests` with the face integrand
`Γᵢ(t)⁻¹ * ((T u - gᵢ) ψ)` regrouped as `(Γᵢ(t)⁻¹ (T u - gᵢ)) ψ` for the generic face-limit lemma
`section3_robin_c1_tests_face_limit` (no hypothesis on `Γ`: the cutoff `φ` is a test of `s8LocalSol`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

/-- The weak identity of `s8LocalSol` extends to compactly supported C¹ tests vanishing on a
collar of the lateral wall. -/
theorem s8_nf_c1_tests : s8_nf_c1_tests_statement := by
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

end PaperFormalization.Internal

end
