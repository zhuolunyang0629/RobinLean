module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import PaperFormalization.Internal.Section5UHContactFace

/-! # Section 5 (Lemma 5.5): contact sidedness -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
section Contact

variable {n : ℕ}

/-- the per-face conclusion of `section5_face_sidedness`, quantified over the radius `ρ`. -/
@[expose] def Section5FaceGood (B : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → 2 * r ≤ ρ →
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R₀ : ℝ), r ≤ R₀ →
      ContinuousOn h (Metric.ball 0 R₀) → h 0 = 0 →
      HasFDerivAt h (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 →
      (∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < R₀ →
        Q.symm (WithLp.toLp 2 (y, h y)) ∈ frontier B) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |h y| < r / 3) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
          (Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ 0 < σ * (t - h y))

theorem section5_face_good {β : ℝ≥0} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : Section2.section2_has_c1beta_boundary β W) :
    ∃ ρ : ℝ, 0 < ρ ∧ Section5FaceGood (W : Set (EuclideanSpace ℝ (Fin n))) ρ := by
  by_cases h0f : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n)))
  · obtain ⟨r₀, hr₀, Q₀, f, hf0, hfC, -, hchart⟩ := hW 0 h0f
    exact section5_face_sidedness W.isOpen hr₀ Q₀ hf0 hfC hchart
  · refine ⟨1, one_pos, ?_⟩
    intro r hr _ Q h R₀ hrR _ hh0 _ hfr
    exfalso
    apply h0f
    have := hfr 0 (by simpa using lt_of_lt_of_le hr hrR)
    rw [hh0] at this
    have e : Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (0 : ℝ))) = 0 := by
      rw [show WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (0 : ℝ)) = 0 from rfl, map_zero]
    rwa [e] at this


theorem section5_contact_aux {R₀ : ℝ} (hR₀ : 0 < R₀) (hn : 2 ≤ n)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) {ρ : Fin 2 → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hgood : ∀ i, Section5FaceGood (B i : Set (EuclideanSpace ℝ (Fin n))) (ρ i))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hgeo : Section3.section3_graph_geometry R₀ c₁ c₂ h)
    (hcl : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hgr : ∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R₀ / 2) (hr2 : ∀ i, 2 * r ≤ ρ i) :
    ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 0 : Set (EuclideanSpace ℝ (Fin n))) ↔ h 0 y < t) ∧
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 1 : Set (EuclideanSpace ℝ (Fin n))) ↔ t < h 1 y) := by
  have hface : ∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |h i y| < r / 3) ∧
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
        (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < σ * (t - h i y)) := by
    intro i
    refine hgood i r hr (hr2 i) Q (h i) R₀ (by linarith) ?_ (hgeo.1 i).1 (hgeo.1 i).2.1 ?_
    · exact (hgeo.1 i).2.2.continuousOn
    · intro y hy
      apply hgr i
      simp [Section3.section3Graph, hy]
  obtain ⟨σ₀, hσ₀, hb₀, hs₀⟩ := hface 0
  obtain ⟨σ₁, hσ₁, hb₁, hs₁⟩ := hface 1
  have hn1 : 0 < n - 1 := by omega
  set y₀ : EuclideanSpace ℝ (Fin (n - 1)) :=
    (r / 2) • (PiLp.single 2 (⟨0, hn1⟩ : Fin (n - 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))) with hy₀def
  have hy₀ : ‖y₀‖ = r / 2 := by
    rw [hy₀def, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    simp
  have hy₀r : ‖y₀‖ < r := by rw [hy₀]; linarith
  have hy₀0 : y₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy₀; linarith
  have hgap : c₁ * (r / 2) ^ 2 ≤ h 0 y₀ - h 1 y₀ := by
    have := hgeo.2.1 y₀ (by rw [mem_ball_zero_iff]; linarith)
    rwa [hy₀] at this
  have hgappos : 0 < h 0 y₀ - h 1 y₀ :=
    lt_of_lt_of_le (mul_pos hc₁ (pow_pos (half_pos hr) 2)) hgap
  have hb0 := abs_lt.1 (hb₀ y₀ hy₀r)
  have hb1 := abs_lt.1 (hb₁ y₀ hy₀r)
  have hnz : ∀ t : ℝ, |t| < r → Q.symm (WithLp.toLp 2 (y₀, t)) ∈ (B 0 : Set (EuclideanSpace ℝ (Fin n))) →
      Q.symm (WithLp.toLp 2 (y₀, t)) ∈ (B 1 : Set (EuclideanSpace ℝ (Fin n))) → False := by
    intro t _ h0m h1m
    have hm : Q.symm (WithLp.toLp 2 (y₀, t)) ∈ closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩
        closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) := ⟨subset_closure h0m, subset_closure h1m⟩
    rw [hcl] at hm
    have h3 : Q.symm (WithLp.toLp 2 (y₀, t)) = 0 := hm
    have h4 : WithLp.toLp 2 (y₀, t) = 0 := by simpa using h3
    have h5 : y₀ = 0 := by
      have := congrArg (fun w => w.fst) h4
      simpa using this
    exact hy₀0 h5
  have hσ₀1 : σ₀ = 1 ∧ σ₁ = -1 := by
    rcases hσ₀ with rfl | rfl <;> rcases hσ₁ with rfl | rfl
    · exfalso
      have ht : |h 0 y₀ + r / 3| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      exact hnz _ ht ((hs₀ y₀ _ hy₀r ht).2 (by linarith)) ((hs₁ y₀ _ hy₀r ht).2 (by linarith))
    · exact ⟨rfl, rfl⟩
    · exfalso
      have ht : |(h 0 y₀ + h 1 y₀) / 2| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      exact hnz _ ht ((hs₀ y₀ _ hy₀r ht).2 (by linarith)) ((hs₁ y₀ _ hy₀r ht).2 (by linarith))
    · exfalso
      have ht : |h 1 y₀ - r / 3| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      exact hnz _ ht ((hs₀ y₀ _ hy₀r ht).2 (by linarith)) ((hs₁ y₀ _ hy₀r ht).2 (by linarith))
  obtain ⟨e₀, e₁⟩ := hσ₀1
  intro y t hy ht
  have k₀ := hs₀ y t hy ht
  have k₁ := hs₁ y t hy ht
  rw [e₀] at k₀
  rw [e₁] at k₁
  constructor
  · rw [k₀]; constructor <;> intro hh <;> linarith
  · rw [k₁]; constructor <;> intro hh <;> linarith

end Contact

theorem section5_contact_sidedness : section5_contact_sidedness_statement := by
  intro n hn β R₀ B hR₀ hB
  have hex := fun i => section5_face_good (B i) (hB i)
  choose ρ hρpos hgood using hex
  have hρ01 : 0 < min (ρ 0) (ρ 1) := lt_min (hρpos 0) (hρpos 1)
  refine ⟨min (min (ρ 0) (ρ 1) / 2) (R₀ / 2), lt_min (half_pos hρ01) (half_pos hR₀),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR₀), ?_⟩
  intro Q h c₁ c₂ hc₁ hc₂ hgeo hcl hgr y t hy ht
  refine section5_contact_aux hR₀ hn B hρpos hgood Q h c₁ c₂ hc₁ hgeo hcl hgr
    (lt_min (half_pos hρ01) (half_pos hR₀)) (min_le_right _ _) ?_ y t hy ht
  intro i
  have := min_le_left (min (ρ 0) (ρ 1) / 2) (R₀ / 2)
  fin_cases i
  · have := min_le_left (ρ 0) (ρ 1); simp only [Fin.zero_eta]; linarith [min_le_left (min (ρ 0) (ρ 1) / 2) (R₀ / 2)]
  · have := min_le_right (ρ 0) (ρ 1); simp only [Fin.mk_one]; linarith [min_le_left (min (ρ 0) (ρ 1) / 2) (R₀ / 2)]

end PaperFormalization.Internal
