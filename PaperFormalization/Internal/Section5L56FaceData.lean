module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5L56FaceChart
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section5UHVerticalAffineLip
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # Lemma 5.6: the face data `g_i = vM ∘ (face chart i)`

`section5_l56_face_data_of` (from the upper collar and the `C¹,β` regularity of the face datum): the faces
lie on `frontier (D i)` (placement transport), the upper collar is available, the inclusion representative
`vM` equals `vMinus` on `D i` (continuity + a.e. equality), and the regularity of the face datum at `Mh := M i` gives the `C¹,β` bounds; `Λ := Λ₀ + Λ₁`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4

/-- The face data, from the upper collar and the regularity of the face datum. -/
theorem section5_l56_face_data_of : section5_l56_face_data_of_statement := by
  intro hL2 hL4 n σ β R₀ M hR₀ hβ hβσ hσ1 hM
  have hβ1 : β ≤ 1 := hβσ.trans hσ1.le
  have HL := fun i : Fin 2 => hL4 n R₀ β (M i) hR₀ hβ hβ1 (hM i)
  choose Λf hΛf HΛf using HL
  refine ⟨Λf 0 + Λf 1, add_nonneg (hΛf 0) (hΛf 1), ?_⟩
  intro B hB_domain hB_c2σ Q h hnorms hfaces ε hε a D hplacement vMinus vM L K₀ hL hv hbd hvMc hae hK
    g
  have hplace := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces
    hplacement
  have hΛle : ∀ i : Fin 2, Λf i ≤ Λf 0 + Λf 1 := by
    intro i
    fin_cases i
    · exact le_add_of_nonneg_right (hΛf 1)
    · exact le_add_of_nonneg_left (hΛf 0)
  have key : ∀ i : Fin 2,
      ContDiffOn ℝ 1 (g i) (Metric.ball 0 R₀) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t| ≤ K₀) ∧
      section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (g i)) +
        section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (g i)) ≤
          ENNReal.ofReal (Λf i * L i) := by
    intro i
    have hb := section5_c2_bounds (h i) (hM i) (hnorms i)
    have hch := section5_l56_face_chart_bounds (hM i) a Q (if i = 0 then ε / 2 else -ε / 2) (h i)
      hb.2.1 hb.2.2
    obtain ⟨Dp, hpd, -, -, -⟩ := hch
    have hpc : ContinuousOn (fun t => a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) (Metric.ball 0 R₀) :=
      fun t ht => (hpd t ht).continuousAt.continuousWithinAt
    have hfront : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∈
          frontier ((fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
            Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
              (B i : Set (EuclideanSpace ℝ (Fin n)))) := by
      intro t ht
      rw [← hplacement i]
      apply hplace.2.1 i
      have e : Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) - a) =
          WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t) := by
        rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
      refine ⟨?_, ?_⟩
      · rw [e, WithLp.toLp_fst]; exact mem_ball_zero_iff.mp ht
      · rw [e, WithLp.toLp_fst, WithLp.toLp_snd]
    have hcol := hL2 n σ (B i) a ((if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) (B i).isOpen
      (hB_c2σ i) R₀ _ hpc hfront
    have hcol' : ∀ t₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
          Metric.ball t₀ ρ ⊆ Metric.ball 0 R₀ ∧
          ∀ t ∈ Metric.ball t₀ ρ, ∀ s : ℝ, 0 < s → s < ρ →
            a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) + s • ν ∈
              (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      intro t₀ ht₀
      rw [hplacement i]
      exact hcol t₀ ht₀
    have hDi : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      fin_cases i
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    have hEq : Set.EqOn vM vMinus (D i : Set (EuclideanSpace ℝ (Fin n))) :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).eqOn_open_of_ae_eq
        (ae_restrict_of_ae_restrict_of_subset hDi hae) (D i).isOpen
        ((hvMc i).mono subset_closure) (hv i).continuousOn
    have H := HΛf i (D i : Set (EuclideanSpace ℝ (Fin n))) a Q (if i = 0 then ε / 2 else -ε / 2) (h i)
      (D i).isOpen hb.2.1 hb.2.2 hcol' vMinus vM (L i) K₀ (hL i) (hv i) (fun x hx => hEq hx)
      (hvMc i) (hbd i) (hK i)
    exact H
  refine ⟨fun i => (key i).1, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact ((key i).1.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
  · have hC : 0 ≤ Λf i * L i := mul_nonneg (hΛf i) (hL i)
    have hd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, ‖fderiv ℝ (g i) t‖ ≤ Λf i * L i :=
      section5_supNorm_le hC (le_self_add.trans (key i).2.2)
    have hlip : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        ‖g i x - g i y‖ ≤ Λf i * L i * ‖x - y‖ := fun x hx y hy =>
      (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((key i).1.differentiableOn (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz)) hd hy hx
    have hw := section5_holderWith_of_lipschitz hR₀ hβ1 hC hlip
    have hsup : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) (g i) < ⊤ := by
      refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := K₀))
      exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact (key i).2.1 x x.2)
    have hsemi : section3HolderSeminorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) (g i) < ⊤ :=
      lt_of_le_of_lt hw.eHolderNorm_le ENNReal.coe_lt_top
    exact ENNReal.add_lt_top.mpr ⟨hsup, hsemi⟩
  · exact lt_of_le_of_lt (le_add_self.trans (key i).2.2) ENNReal.ofReal_lt_top
  · exact (key i).2.1 0 (Metric.mem_ball_self hR₀)
  · exact (key i).2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΛle i) (hL i)))

end PaperFormalization.Internal

end
