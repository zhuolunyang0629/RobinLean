module

public import PaperFormalization.Internal.Section7LinearPosCore
public import PaperFormalization.Internal.Section7LinearComparison
public import PaperFormalization.Internal.Section7LinearGreenConfig
public import PaperFormalization.Internal.Section7LinearConfigNull
public import PaperFormalization.Internal.Section7LinearOfNodes
public import PaperFormalization.Internal.Section7LinearOddOfNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 7, Lemma 7.3 (`linear_lower`): assembly

Node POS in the Lemma 7.3 configuration: centres `cᵢ = ±(1 + ε/2) eₙ` on `{x₁ = 0}`, comparison function `v₊ = x₁`,
`v₋ = x₁ / (1 + kᵢγ)` on `Dᵢ`, Green identities, null equators, then the comparison argument
`section7_linear_pos_core`; the hyperplane `{x₁ = 0}` is Lebesgue-null. Lemma 7.3 follows from Nodes ODD and POS. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- **Node POS.** The two lower bounds on the half space `{x₁ ≥ 0}` for an odd Robin solution. -/
theorem section7_linear_positive_half : section7_linear_positive_half_statement := by
  intro n hn γ hγ hγ1 k hk ε hε hε4 i₁ iₙ eₙ Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap_value U SΩ φ hφ u hu hodd1 hodd2 hodd3 hodd4
  have hne : i₁ ≠ iₙ := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = n - 1 at h'
    omega
  have hΩR : ∀ x, gt836ReflectionIsometry i₁ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (Ω : Set
      (EuclideanSpace ℝ (Fin n))) := fun x =>
    gt836ReflectionIsometry_mem_ball i₁ 5 x
  have hDR : ∀ i x, gt836ReflectionIsometry i₁ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (D i
      : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i x => section7_linear_refl_mem_ball_axis hne _ 1 x
  have hconnΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 5).isConnected (Metric.nonempty_ball.2 (by
        norm_num))
  have hconnD : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i =>
    (convex_ball _ (1 : ℝ)).isConnected (Metric.nonempty_ball.2 one_pos)
  have hc := section7_linear_config_centres (n := n) hne hε hε4
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set
      (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y :=
    ⟨ε, hε, hgap_value⟩
  have gg := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      hgap
  have hnull := section7_linear_config_equator_null hn i₁ _ hc.1
  have hnullV : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (frontier ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
      (EuclideanSpace ℝ (Fin n))) ∩
      {x | x i₁ = 0}) = 0 := by
    rw [TopologicalSpace.Opens.coe_sup]
    exact hnull.2
  have hoddV : ∀ᵐ x ∂volume.restrict ((D 0 ⊔ D 1 : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
      u.val.snd.fst (gt836ReflectionIsometry i₁ x) = -u.val.snd.fst x := by
    rw [TopologicalSpace.Opens.coe_sup]
    exact hodd3
  have hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
          (EuclideanSpace ℝ (Fin n))) := fun i => by
    rw [TopologicalSpace.Opens.coe_sup]
    exact section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside
      hclearance hgap i
  have hVD : ∀ x ∈ ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
      (EuclideanSpace ℝ (Fin n))),
      ∃ i, x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) := fun x hx => by
    rw [TopologicalSpace.Opens.coe_sup] at hx
    rcases hx with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  let b : Fin 2 → ℝ := fun i => 1 / (1 + k i * γ)
  have hkγ : ∀ i, 0 < k i * γ := fun i => mul_pos (hk i) hγ
  have hb0 : ∀ i, 0 < b i := fun i => one_div_pos.mpr (by linarith [hkγ i])
  have hb1 : ∀ i, b i ≤ 1 := fun i => by
    show 1 / (1 + k i * γ) ≤ 1
    rw [div_le_one (by linarith [hkγ i])]
    linarith [hkγ i]
  have hkb : ∀ i, k i * b i = γ⁻¹ * (1 - b i) := fun i => by
    have h1 : (1 + k i * γ) ≠ 0 := by linarith [hkγ i]
    show k i * (1 / (1 + k i * γ)) = γ⁻¹ * (1 - 1 / (1 + k i * γ))
    field_simp
    ring
  have hvp := section7_linear_h1_linear hn i₁ gg.1.1 gg.1.2 1
  have hvm := section7_linear_comparison_minus hn i₁ gg.2.1 gg.2.2 D
    (fun i => Metric.closedBall ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1)
    (fun i => isCompact_closedBall _ _) hc.2.2 (fun i => Metric.ball_subset_closedBall)
    (fun i => frontier_subset_closure.trans Metric.closure_ball_subset_closedBall)
    (section7_linear_sub_sup D) hDV hVD (section7_linear_refl_sup i₁ D hDR) hDR b
  let v : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) :=
    ⟨WithLp.toLp 2 (hvp.choose.val, hvm.choose.val), ⟨hvp.choose.property, hvm.choose.property⟩⟩
  have hgr := section7_linear_green n hn ε hε hε4 hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap_value
  have hcore := section7_linear_pos_core n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap hconnΩ hconnD γ hγ hγ1 k hk i₁ b hb0 hb1 hkb hΩR hDR hnull.1 hnullV φ hφ u v
    hu hodd1 hoddV hvp.choose_spec.1 hvp.choose_spec.2.1 hvp.choose_spec.2.2 hvm.choose_spec.1
    hvm.choose_spec.2.1 hvm.choose_spec.2.2.1 hvm.choose_spec.2.2.2 hgr.1 hgr.2
  have hplane : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ {x :
      EuclideanSpace ℝ (Fin n) | x i₁ = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (gt836Reflection_plane_null i₁)
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [hcore.1, ae_restrict_of_ae hplane] with x h1 h2 hx
    exact h1 (lt_of_le_of_ne hx (Ne.symm h2))
  · filter_upwards [hcore.2 i, ae_restrict_of_ae hplane] with x h1 h2 hx
    have h3 := h1 (lt_of_le_of_ne hx (Ne.symm h2))
    have e : b i * x i₁ = x i₁ / (1 + k i * γ) := one_div_mul_eq_div _ _
    rw [← e]
    exact h3

/-- **Lemma 7.3 (`linear_lower`).** -/
theorem section7_linear_lower : linear_lower_statement :=
  linear_lower_of_nodes
    (section7_linear_reflection_of_nodes section7_linear_solution_reflection
        section7_linear_uniqueness)
    section7_linear_positive_half

end PaperFormalization.Internal

end
