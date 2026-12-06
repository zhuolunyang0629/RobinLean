module

public import PaperFormalization.Internal.Section2InclusionNeumannStatement
public import PaperFormalization.Internal.GT836LocalConormalStatement
import PaperFormalization.Internal.Section2FixedShapeCharacter
import PaperFormalization.Internal.Section2InclusionNeumannTranslate
import PaperFormalization.Internal.GT836ConormalCoverGlue
import PaperFormalization.Internal.GT836ConormalCoverInterior
import PaperFormalization.Internal.Section5UHBridgeBoundary
import PaperFormalization.Internal.Section2NormBoundary
import PaperFormalization.Internal.DongLiSuppliedH1Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-! # Inclusion Neumann `C¹,β` estimate (`inclusion_neumann_c1beta_of_inputs_statement`), conditional on the local conormal estimate

Route: Lemma 5.5 (`section5_c2sigma_chart_c1beta_boundary`) gives the `C¹,β` boundary of
`B`, `section2_fixed_shape_character` a uniform radius `r` and bound `M`, transported to the translate
`D = B + c` unchanged. Every point of `D` within `ρ / 2` of `∂D` (`ρ = r / (8 (M + 1))`) lies in a local conormal patch
`D ∩ B(a, ρ)` of a frontier point `a`; every other point `x` has `B(x, ρ / 2) ⊆ D` and the interior estimate
(`gt836_v10_interior`) applies on `B(x, ρ / 8)`. Pairs closer than `ρ / 8` share a patch; gluing of representatives
(`gt836_v10_glue`) glues at pair scale `ρ / 8`. No connectedness of `B` is used; the constant is chosen
before `c`, so it is translation invariant. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

/-- The inclusion Neumann `C¹,β` estimate conditional on the local conormal estimate (`gt836_local_conormal_statement`, which carries the GT 8.36 input as its own
hypothesis): the Neumann `C¹,β` estimate on every translate `D = B + c` of a fixed bounded `C²,σ`
inclusion `B`, conditional on the GT 8.36 input. The constant depends on `(n, σ, β, B)` only. -/
theorem inclusion_neumann_c1beta_of_conormal :
    gt836_local_conormal_statement → inclusion_neumann_c1beta_of_inputs_statement := by
  intro hV10 hGT n hn σ β hβ hβ1 B hBb hBc2
  have hB1 : section2_has_c1beta_boundary β B :=
    section5_c2sigma_chart_c1beta_boundary n σ β hβ1.le B hBc2
  obtain ⟨r, M, hchar⟩ := section2_fixed_shape_character n β B hBb hB1
  have hr : 0 < r := hchar.1
  have hM : 0 < M := hchar.2.1
  have hV := hV10 hGT
  dsimp only at hV
  obtain ⟨C₁, hC₁, hV'⟩ := hV n hn β hβ hβ1 r M hr hM
  have hρ : 0 < r / (8 * (M + 1)) := by positivity
  set ρ : ℝ := r / (8 * (M + 1)) with hρdef
  obtain ⟨C₂, hC₂, hI⟩ := gt836_v10_interior hGT n hn β hβ hβ1 (ρ / 8) (by positivity)
  have hs₀ : 0 < ρ / 8 := by positivity
  have hCm : 0 < max C₁ C₂ := lt_max_of_lt_left hC₁
  refine ⟨(3 + 2 / (ρ / 8) ^ (β : ℝ)) * max C₁ C₂, by positivity, ?_⟩
  intro c D hD w q Kw Kq hKw hKq hqc hqH hwinf hweak
  have hDb := section2_inclusion_neumann_bounded_translate hD hBb
  have hcharD := section2_inclusion_neumann_character_translate β r M hD hchar
  have hDl : Geometry.has_lipschitz_boundary D :=
    dongli_supplied_h1_lipschitz (section2_character_boundary n β r M D hcharD)
  have hqH' : section3SupNorm (frontier (D : Set (EuclideanSpace ℝ (Fin n)))) q +
      section3HolderSeminorm β (frontier (D : Set (EuclideanSpace ℝ (Fin n)))) q ≤
        ENNReal.ofReal Kq := hqH
  have hN : ∀ a : EuclideanSpace ℝ (Fin n),
      section3SupNorm (frontier (D : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q +
        section3HolderSeminorm β (frontier (D : Set (EuclideanSpace ℝ (Fin n))) ∩
          Metric.ball a r) q ≤ ENNReal.ofReal Kq := fun a =>
    (add_le_add (section2_inclusion_neumann_supNorm_mono Set.inter_subset_left q)
      (section2_inclusion_neumann_holder_mono β Set.inter_subset_left q)).trans hqH'
  have hKK : ENNReal.ofReal (max C₁ C₂) * (ENNReal.ofReal Kw + ENNReal.ofReal Kq) =
      ENNReal.ofReal (max C₁ C₂ * (Kw + Kq)) := by
    rw [← ENNReal.ofReal_add hKw hKq, ← ENNReal.ofReal_mul hCm.le]
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := gt836_v10_glue β hβ (D : Set (EuclideanSpace ℝ (Fin n)))
    D.isOpen (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (ρ / 8) hs₀
    (ENNReal.ofReal (max C₁ C₂ * (Kw + Kq))) (by
      intro x hx
      by_cases hcase : ∃ a ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n))), dist x a < ρ / 2
      · obtain ⟨a, ha, hxa⟩ := hcase
        obtain ⟨Q, b, hb0, hbC, hbM, hgraph⟩ := hcharD.2.2 a ha
        obtain ⟨v, hv, hvC, hvae, hvb⟩ := hV' D hDb hDl a ha Q b hb0 hbC hbM hgraph w q
          (hqc.mono Set.inter_subset_left) ((hN a).trans_lt ENNReal.ofReal_lt_top)
          (fun ψ hψ hψc _ => hweak ψ hψ hψc)
        refine ⟨_, v, D.isOpen.inter Metric.isOpen_ball, ?_, hvC, hvae, hv, hvb.trans ?_⟩
        · intro x' hx' hxx'
          refine ⟨hx', Metric.mem_ball.2 ?_⟩
          linarith [dist_triangle x' x a, dist_comm x x']
        · rw [← hKK]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (add_le_add ?_ (hN a))
          exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
            hwinf
      · have hcase' : ∀ a ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n))), ρ / 2 ≤ dist x a :=
          fun a ha => le_of_not_gt fun h => hcase ⟨a, ha, h⟩
        have hball : Metric.ball x (ρ / 2) ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) := by
          refine IsPreconnected.subset_of_closure_inter_subset
            (convex_ball x (ρ / 2)).isPreconnected D.isOpen
            ⟨x, Metric.mem_ball_self (by positivity), hx⟩ ?_
          rintro z ⟨hzcl, hzB⟩
          by_contra hzD
          have hzf : z ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n))) :=
            ⟨hzcl, by rwa [D.isOpen.interior_eq]⟩
          have := hcase' z hzf
          rw [Metric.mem_ball] at hzB
          linarith [dist_comm x z]
        have hsub : Metric.ball x (2 * (ρ / 8)) ⊆
            (D : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x (ρ / 2) := by
          intro z hz
          have hz' : z ∈ Metric.ball x (ρ / 2) := Metric.ball_subset_ball (by linarith) hz
          exact ⟨hball hz', hz'⟩
        obtain ⟨v, hv, hvC, hvae, hvb⟩ :=
          hI D w q x x (ρ / 2) hsub (fun ψ hψ hψc _ => hweak ψ hψ hψc)
        refine ⟨_, v, Metric.isOpen_ball, ?_, hvC, hvae, hv, hvb.trans ?_⟩
        · intro x' _ hxx'
          exact Metric.mem_ball.2 (by rw [dist_comm]; exact hxx')
        · rw [← hKK]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) ?_
          exact ((eLpNorm_mono_measure _
            (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hwinf).trans le_self_add)
  refine ⟨v, hvC, hvae, ?_⟩
  have hle : section3SupNorm (D : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) +
      section3HolderSeminorm β (D : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) ≤
        section2C1BetaNorm β (D : Set (EuclideanSpace ℝ (Fin n))) ⟨v, hv⟩ := by
    unfold section2C1BetaNorm
    rw [add_assoc]
    exact le_add_self
  refine hle.trans (hvb.trans (le_of_eq ?_))
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 + 2 / (ρ / 8) ^ (β : ℝ))]

end PaperFormalization.Internal

end
