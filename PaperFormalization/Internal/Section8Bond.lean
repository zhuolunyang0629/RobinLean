module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8BondRef
public import PaperFormalization.Internal.Section8BondLift
public import PaperFormalization.Internal.Section8BondCompose
public import PaperFormalization.Internal.Section8BondGraph
public import PaperFormalization.Internal.Section8BondFace

/-! # Section 8: face bonding

`Γᵢ(t) = gᵢ(Q⁻¹(t, hᵢ t))` on the face chart; the constant `Λ` comes from the reference bonding
`g` on the compact `∂Bᵢ`, and from `M` through the `C²,σ` norms of the graphs (never from `c₂`). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_bonding_faces : A52.s8_bonding_faces_statement := by
  intro n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded γ₀ hγ₀ g hg_lower hg_c11
  have hper : ∀ i, ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧ ContDiffOn ℝ 1 (g i) O ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (g i)) O ∧
      ∃ Gm G1 Lg : ℝ, 0 ≤ Gm ∧ 0 ≤ G1 ∧ 0 ≤ Lg ∧
        (∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), |g i y| ≤ Gm) ∧
        (∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ (g i) y‖ ≤ G1) ∧
        (∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
          ∀ y' ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
            |g i y - g i y'| ≤ Lg * dist y y') := by
    intro i
    obtain ⟨O, hO, hFO, hC, K, hK⟩ := hg_c11 i
    obtain ⟨Gm, G1, Lg, h1, h2, h3, h4, h5, h6⟩ := section8_bond_ref_constants _ O
      (section8_bond_frontier_isCompact _ (hB_bounded i)) hO hFO (g i) hC K hK
    exact ⟨O, hO, hFO, hC, K, hK, Gm, G1, Lg, h1, h2, h3, h4, h5, h6⟩
  choose O hO hFO hC K hK Gm G1 Lg hGm hG1 hLg hval hder hlip using hper
  set Lh : ℝ := 1 + M 0 + M 1 with hLh
  have hLh0 : 0 ≤ Lh := by linarith [hM 0, hM 1]
  set s : Fin 2 → ℝ := fun i =>
    Gm i + G1 i * (1 + Lh) + (K i : ℝ) * (1 + Lh) * (1 + Lh) + G1 i * Lh + Lg i with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    have := (K i).2
    have := hGm i; have := hG1 i; have := hLg i
    simp only [hs]; positivity
  have hsle : ∀ i, s i ≤ s 0 + s 1 := fun i => by
    fin_cases i <;> simp <;> linarith [hs0 0, hs0 1]
  refine ⟨1 + (s 0 + s 1), by linarith [hs0 0, hs0 1], ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement γ hγ_ref
  set Λ : ℝ := 1 + (s 0 + s 1) with hΛ
  have hgb := fun i => section8_bond_graph_bounds σ R₀ c₁ c₂ M h hR₀ hM hgraphs hnorms i
  have hR0 : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    Metric.mem_ball_self hR₀
  -- the lifted point lies on `∂Bᵢ`
  have hlift : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      section8BondLift Q (h i).val t ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i t ht => hfaces i (section8_bond_lift_mem_graph Q R₀ (fun i => (h i).val) i ht)
  -- pull-back of a point of `∂Dᵢ`
  have hpt : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
        x = a + y + (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) ∧ γ i x = g i y := by
    intro i x hx
    obtain ⟨y, hy, hxy⟩ := section8_bond_frontier_point a _ _ _ (hplacement i) hx
    refine ⟨y, hy, hxy, ?_⟩
    rw [hγ_ref i x hx]
    congr 1
    rw [hxy]; abel
  have hΓ : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      s8FacePull n a Q ε (fun i => (h i).val) γ i t = g i (section8BondLift Q (h i).val t) := by
    intro i t ht
    have hmem := section8_bond_translate_mem a
      ((if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
      _ _ (hplacement i) (hlift i t ht)
    have h1 := section8_bond_face_point Q a (if i = 0 then ε / 2 else -ε / 2) (h i).val t
    have hmem' : a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∈
        frontier (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [h1]; exact hmem
    obtain ⟨y, hy, hxy, hγy⟩ := hpt i _ hmem'
    unfold s8FacePull
    rw [hγy]
    have h2 := h1.symm.trans hxy
    have h3 : section8BondLift Q (h i).val t = y := add_left_cancel (add_right_cancel h2)
    rw [h3]
  have hcomp := fun i => section8_bond_compose Q R₀ (h i).val (hgb i).1 Lh hLh0 (hgb i).2.2.1
    (hgb i).2.2.2 (g i) (frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) (O i) (hO i) (hFO i)
    (hC i) (K i) (hK i) (G1 i) (hG1 i) (hder i) (hlift i)
  have hball : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) := Metric.isOpen_ball
  have hfd : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      fderiv ℝ (s8FacePull n a Q ε (fun i => (h i).val) γ i) t =
        fderiv ℝ (fun t => g i (section8BondLift Q (h i).val t)) t := fun i t ht =>
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (hball.mem_nhds ht) (fun x hx => hΓ i x hx))
  have hgΛ : ∀ i, Gm i ≤ Λ ∧ G1 i * (1 + Lh) ≤ Λ ∧
      (K i : ℝ) * (1 + Lh) * (1 + Lh) + G1 i * Lh ≤ Λ ∧ Lg i ≤ Λ := fun i => by
    have := hsle i
    have := (K i).2
    have := hGm i; have := hG1 i; have := hLg i
    have : 0 ≤ (K i : ℝ) * (1 + Lh) * (1 + Lh) := by positivity
    have : 0 ≤ G1 i * (1 + Lh) := by positivity
    have : 0 ≤ G1 i * Lh := by positivity
    simp only [hs] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, fun t ht t' ht' => ?_⟩
    · rw [hΓ i t ht]
      refine ⟨hg_lower i _ (hlift i t ht), ?_⟩
      exact (le_abs_self _).trans ((hval i _ (hlift i t ht)).trans (hgΛ i).1)
    · exact (hcomp i).1.congr (fun t ht => hΓ i t ht)
    · rw [hfd i t ht]
      exact ((hcomp i).2.1 t ht).trans (by linarith [(hgΛ i).2.1, mul_comm (G1 i) (1 + Lh)])
    · rw [hfd i t ht, hfd i t' ht']
      refine ((hcomp i).2.2 t ht t' ht').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [(hgΛ i).2.2.1]
  · intro i
    rw [hΓ i 0 hR0, section8_bond_lift_zero Q _ (hgb i).2.1]
  · intro i x hx
    obtain ⟨y, hy, -, hγy⟩ := hpt i x hx
    rw [hγy]
    exact ⟨hg_lower i y hy, (le_abs_self _).trans ((hval i y hy).trans (hgΛ i).1)⟩
  · intro i
    have hcont : ContinuousOn (fun x => g i (x - a - (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine ((hC i).continuousOn).comp (by fun_prop) (fun x hx => ?_)
      obtain ⟨y, hy, hxy, -⟩ := hpt i x hx
      have : x - a - (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) = y := by
        rw [hxy]; abel
      exact hFO i (this ▸ hy)
    exact hcont.congr (fun x hx => hγ_ref i x hx)
  · intro i x hx x' hx'
    obtain ⟨y, hy, hxy, hγy⟩ := hpt i x hx
    obtain ⟨y', hy', hxy', hγy'⟩ := hpt i x' hx'
    rw [hγy, hγy']
    have hd : dist x x' = dist y y' := by
      rw [dist_eq_norm, dist_eq_norm, hxy, hxy']
      congr 1; abel
    rw [hd]
    exact (hlip i y hy y' hy').trans (mul_le_mul_of_nonneg_right (by linarith [(hgΛ i).2.2.2])
      dist_nonneg)

end PaperFormalization.Internal

end
