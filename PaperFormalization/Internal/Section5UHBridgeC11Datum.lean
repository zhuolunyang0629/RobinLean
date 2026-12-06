module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHCutoffExtension
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Topology.MetricSpace.HolderNorm

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-! Bridge lemma: the `hf_c11` datum hypothesis gives finite boundary norms. -/

/-- The `hf_c11` datum hypothesis of Lemma 5.5 gives a finite Section 2 boundary C¹,β norm
and a finite pointwise boundary supremum `Aφ`. -/
@[expose] def section5_c11_datum_boundary_norm_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0), β ≤ 1 → ∀ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
  (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) →
  Section2.section2BoundaryC1BetaNorm β (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f < ⊤ ∧
  Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f < ⊤

theorem section5_c11_datum_boundary_norm : section5_c11_datum_boundary_norm_statement := by
  intro n β hβ Ω hΩb f ⟨O, hO, hfr, hC1, K, hK⟩
  set S : Set (EuclideanSpace ℝ (Fin n)) := frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) with hSdef
  have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩb.closure.subset frontier_subset_closure)
  obtain ⟨F, hF, hEq, ⟨M, hM⟩, L, hL⟩ := section5_cutoff_extension S O hS hO hfr f hC1 K hK
  have hsupF : section3SupNorm Set.univ F < ⊤ :=
    lt_of_le_of_lt (iSup_le fun x => ENNReal.ofReal_le_ofReal (hM x.1).1) ENNReal.ofReal_lt_top
  have hsupD : section3SupNorm Set.univ (fderiv ℝ F) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun x => ENNReal.ofReal_le_ofReal (hM x.1).2) ENNReal.ofReal_lt_top
  have hHol : section3HolderSeminorm β Set.univ (fderiv ℝ F) < ⊤ := by
    unfold section3HolderSeminorm
    rw [eHolderNorm_lt_top]
    let g : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun x => fderiv ℝ F x
    show MemHolder β g
    have hLip : HolderOnWith L 1 g Set.univ := by
      rw [holderOnWith_univ, holderWith_one]
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [g, Subtype.dist_eq] using hL.dist_le_mul x.1 y.1
    have hBd : HolderOnWith (Real.toNNReal (2 * M)) 0 g Set.univ := by
      intro x _ y _
      simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (Real.le_coe_toNNReal _)
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hM x.1).2, (hM y.1).2])
    have ht : β + (1 - β) = 1 := add_tsub_cancel_of_le hβ
    have h := hLip.interpolate hBd ht
    have e : (1 : ℝ≥0) * β + 0 * (1 - β) = β := by simp
    rw [e] at h
    exact (holderOnWith_univ.1 h).memHolder
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (iInf_le_of_le F (iInf_le_of_le hF (iInf_le_of_le hEq le_rfl))) ?_
    unfold section2C1BetaNorm
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hsupF, hsupD⟩, hHol⟩
  · refine lt_of_le_of_lt (iSup_le fun x => ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_lt_top (r := M))
    rw [← hEq x.2]; exact (hM x.1).1


end PaperFormalization.Internal

end
