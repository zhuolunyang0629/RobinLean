module

public import PaperFormalization.Internal.Section8NFSlabSide
public import PaperFormalization.Internal.Section8NFStatements
public import PaperFormalization.Internal.Section3NeumannFormFaces
import Mathlib.Tactic.Ring

/-! # Section 8, the Neumann form identity, the variable face step

* `s8NF_face_side`: one weighted Robin face integral `∫ Γᵢ⁻¹ ((τ - gᵢ) ψ)` as `r^(n-1)` times a rescaled
  integral, by the Section 5 `section3NF_face_side` applied to the weighted data `Γ⁻¹g`, `Γ⁻¹τ` (continuity and
  `|Γ⁻¹| ≤ γ₀⁻¹` from `s8FaceBonding`).
* `s8_nf_faces : s8_nf_faces_statement`: variable-coefficient copy of
  `section3_neumann_form_faces` with the variable face side and slab side. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- Face side of the variable face step (weighted data `Γ⁻¹g`, `Γ⁻¹τ`). -/
theorem s8NF_face_side {γ₀ Λ R c₁ c₂ ε r : ℝ} (hγ₀ : 0 < γ₀) (hε : 0 < ε) (hr : 0 < r)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hΓ : s8FaceBonding R γ₀ Λ Γ) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (g : Fin 2 → Section4FlatteningE (n - 1) → ℝ) (Sg : Fin 2 → ℝ)
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    (hgb : ∀ i, ∀ t ∈ Metric.ball 0 R, |g i t| ≤ Sg i)
    {ζ : Section4FlatteningE n → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2})
    (ψ : Section4FlatteningE n → ℝ) (hψ : ∀ x, ψ x =
      if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0)
    (τ0 : Section4FlatteningE n → ℝ) (τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (μ : Measure (Section4FlatteningE n)) (i : Fin 2)
    (hface : ∀ f : Section4FlatteningE n → ℝ, (∫ x, f x ∂μ) =
      ∫ t in Metric.ball 0 R, f (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
    (hτ0 : ∀ t, τ0 (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = τ i t)
    (hτ : MemLp (τ i) 2 (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R))) :
    (∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((τ0 x - g i (Q (x - a)).fst) * ψ x) ∂μ) =
        r ^ (n - 1) * ∫ z' in Metric.ball 0 2,
          section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ i z' ∧
      Integrable (section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ i)
        (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2)) := by
  have hΓpos : ∀ j, ∀ t ∈ Metric.ball (0 : Section4FlatteningE (n - 1)) R, 0 < Γ j t :=
    fun j t ht => hγ₀.trans_le ((hΓ j).1 t ht).1
  have hΓi : ∀ j, ContinuousOn (Γ j)⁻¹ (Metric.ball 0 R) :=
    fun j => (hΓ j).2.1.continuousOn.inv₀ fun t ht => (hΓpos j t ht).ne'
  have hΓb : ∀ j, ∀ t ∈ Metric.ball (0 : Section4FlatteningE (n - 1)) R, |(Γ j t)⁻¹| ≤ γ₀⁻¹ :=
    fun j t ht => by
      rw [abs_of_pos (inv_pos.2 (hΓpos j t ht))]
      exact inv_anti₀ hγ₀ ((hΓ j).1 t ht).1
  have hτ' : MemLp (s8NFWeighted Γ τ i) 2
      (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R)) := by
    refine hτ.of_le_mul (c := γ₀⁻¹) (((hΓi i).aestronglyMeasurable measurableSet_ball).mul
      hτ.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun t ht => ?_)
    show ‖(Γ i t)⁻¹ * τ i t‖ ≤ γ₀⁻¹ * ‖τ i t‖
    rw [norm_mul, Real.norm_eq_abs ((Γ i t)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hΓb i t ht) (norm_nonneg _)
  have key := section3NF_face_side hε hr hc₁ hc₂ hg a Q hball (s8NFWeighted Γ g)
    (fun j => γ₀⁻¹ * Sg j) (fun j => (hΓi j).mul (hgc j))
    (fun j t ht => by
      show |(Γ j t)⁻¹ * g j t| ≤ γ₀⁻¹ * Sg j
      rw [abs_mul]
      exact mul_le_mul (hΓb j t ht) (hgb j t ht) (abs_nonneg _) (inv_pos.2 hγ₀).le)
    hζ hζc hζs ψ hψ (fun x => (Γ i (Q (x - a)).fst)⁻¹ * τ0 x) (s8NFWeighted Γ τ) μ i hface
    (fun t => by
      simp only [s8NFWeighted, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
        WithLp.toLp_fst, hτ0])
    hτ'
  refine ⟨?_, key.2⟩
  rw [← key.1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [s8NFWeighted]
  ring

/-- The variable face step of the Neumann form identity. -/
theorem s8_nf_faces : s8_nf_faces_statement := by
  intro n hn β γ₀ Λ R c₁ c₂ ε hβ hγ₀ hR hc₁ hc₂ hε a Q h hg W hb hl hW Γ g u hΓ hgH hsol hP3a hP3b
    ξ hξ r hlegal T Ψ P w Dw ζ hζ hζc hζs ψ hψ
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨hr0, -, -, hrR0, hball0, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have hr : 0 < r := hr0
  have hrR : r ≤ R / 2 := hrR0
  have hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R := hball0
  have hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r := fun t ht => (hthick t ht).1
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  let Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨P, section3NF_slab_isOpen Q r⟩
  obtain ⟨hwg, hwL2, hDwL2⟩ :=
    section3_neumann_form_h1 hn hR hc₁ hc₂ hε a Q h hg W hW u ξ hξ hlegal Pₒ rfl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    Section2.boundary_trace n hn W hb hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
  have hEnd := section3NF_fibre_endpoints hn hε hr hR hc₁ hc₂ hg a Q hball
    (fun x => u.val.fst x) (fun x => u.val.snd x) tr hP3b Pₒ rfl hwg hwL2 hDwL2
  have hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R) := fun i =>
    section3NF_continuousOn_of_holderNorm β hβ _ _ (hgH i)
  have hgb : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ (section3SupNorm (Metric.ball 0 R) (g i)).toReal := fun i t ht =>
    section3NF_supNorm_toReal _ _ ((section3HolderNorm_lt_top_iff β _ _).1 (hgH i)).1.ne t ht
  have hface : ∀ i : Fin 2, (∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x -
        g i (Q (x - a)).fst) * ψ x) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
        r ^ (n - 1) * ∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ tr) Q ξ r ζ i z' ∧
      Integrable (section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ tr) Q ξ r ζ i)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 2)) := fun i =>
    s8NF_face_side hγ₀ hε hr hc₁ hc₂ hg hΓ a Q hball g _ hgc hgb hζ.continuous hζc hζs ψ hψ
      (Section2.boundary_trace n hn W hb hl u) tr _ i (hP3a i).1 (fun t => rfl)
      (section3C1_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hg W hb hl hW u i)
  obtain ⟨hf0, hF0⟩ := hface 0
  obtain ⟨hf1, hF1⟩ := hface 1
  have hS := s8NF_slab_side hβ hγ₀ hr hrR hc₂ hκ₁ hg hΓ hgH Q hball hsix htwo (ε := ε) hζ1 hζc
    w Dw tr hwL2 hDwL2 hEnd hF0 hF1
  have hpow : r ^ (n - 1) = r ^ (n - 2) * r := by
    rw [← pow_succ]
    congr 1
    omega
  rw [Fin.sum_univ_two, hf0, hf1, hpow]
  calc _ = r ^ (n - 2) * (r *
        ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ tr) Q ξ r ζ 0 z') +
          ∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ tr) Q ξ r ζ 1 z')) := by ring
    _ = _ := congrArg (r ^ (n - 2) * ·) hS.symm

end PaperFormalization.Internal

end
