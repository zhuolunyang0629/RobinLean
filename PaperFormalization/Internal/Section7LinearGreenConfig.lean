module

public import PaperFormalization.Internal.Section7LinearPosStatements
public import PaperFormalization.Internal.Section7LinearGreenH1
public import PaperFormalization.Internal.Section2PhaseBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-! # Section 7, Lemma 7.3: the configuration instance -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- Geometry of the two inclusion centres `cᵢ = ±(1 + ε/2) eₙ`. -/
theorem section7_linear_config_centres {n : ℕ} {i₁ iₙ : Fin n} (hne : i₁ ≠ iₙ) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    let c : Fin 2 → EuclideanSpace ℝ (Fin n) := fun i =>
      (if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • EuclideanSpace.single iₙ (1 : ℝ)
    (∀ i, c i i₁ = 0) ∧ (∀ i, closedBall (c i) 1 ⊆ ball 0 5) ∧
      Disjoint (closedBall (c 0) 1) (closedBall (c 1) 1) := by
  intro c
  have hnorm : ∀ i, ‖c i‖ = 1 + ε / 2 := fun i => by
    have h : ‖c i‖ = |(if i = 0 then 1 + ε / 2 else -(1 + ε / 2))| := by
      simp only [c, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    rw [h]
    split_ifs
    · exact abs_eq_self.mpr (by linarith)
    · rw [abs_neg]
      exact abs_eq_self.mpr (by linarith)
  refine ⟨fun i => ?_, fun i x hx => ?_, closedBall_disjoint_closedBall ?_⟩
  · simp only [c, PiLp.smul_apply, PiLp.single_apply, hne, if_false, smul_eq_mul, mul_zero]
  · rw [mem_ball_zero_iff]
    have h1 := norm_le_of_mem_closedBall hx
    have h2 := norm_sub_norm_le x (c i)
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [hnorm i]
  · have e : c 0 - c 1 = (2 + ε) • EuclideanSpace.single iₙ (1 : ℝ) := by
      show (if (0 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • EuclideanSpace.single iₙ (1 : ℝ) -
        (if (1 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • EuclideanSpace.single iₙ (1 : ℝ) = _
      rw [if_pos rfl, if_neg (by decide), ← sub_smul]
      congr 1
      ring
    rw [dist_eq_norm, e, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 2 + ε by linarith)]
    linarith

/-- **Green identities (configuration).** -/
theorem section7_linear_green : section7_linear_green_statement := by
  intro n hn ε hε hε4 i₁ iₙ eₙ Ω D hΩb hΩl hDl hDin hcl hgap U V σ g Tplus Tminus
  have hne : i₁ ≠ iₙ := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = n - 1 at h'
    omega
  obtain ⟨hc, hsub, hdisj⟩ := section7_linear_config_centres (n := n) hne hε hε4
  have hfrΩ : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) = sphere 0 5 := frontier_ball 0 (by norm_num)
  have hfrD : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) =
      sphere ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1 := fun i =>
    frontier_ball _ one_ne_zero
  have h1 := section2_frontier_outer_subset n Ω D hΩb hΩl hDl hDin hcl ⟨ε, hε, hgap⟩
  have h2 := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩl hDl hDin hcl ⟨ε, hε, hgap⟩
  have h3 := section2_frontier_inclusion_subset_union n Ω D hΩb hΩl hDl hDin hcl ⟨ε, hε, hgap⟩
  refine ⟨fun f => ?_, fun f i => ?_⟩
  · have hm := section7_linear_green_matrix_h1 hn i₁ g.1.1 g.1.2 _ hc hsub hdisj rfl
      (hfrΩ ▸ h1) (fun i => hfrD i ▸ h2 i) f
    change _ = (∫ x, _ ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) -
      ∑ i : Fin 2, ∫ x, _ ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
    rw [hfrΩ]
    simp only [hfrD]
    exact hm
  · have hb := section7_linear_green_ball_h1 hn i₁ g.2.1 g.2.2 (hc i)
      (fun x hx => (show x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 by
        fin_cases i
        · exact Or.inl hx
        · exact Or.inr hx)) (hfrD i ▸ h3 i) f
    change _ = ∫ x, _ ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
    rw [hfrD i]
    exact hb

end PaperFormalization.Internal

end
