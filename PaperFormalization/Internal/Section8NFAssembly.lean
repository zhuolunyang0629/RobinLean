module

public import PaperFormalization.Internal.Section8NFStatements
public import PaperFormalization.Internal.Section8NFCoefficients
public import PaperFormalization.Internal.Section3NeumannFormIdentity
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import PaperFormalization.Internal.Section3TraceFibreC1
import Mathlib.Tactic.LinearCombination

/-! # Section 8, the Neumann form identity: assembly from the `C¹`-test extension, the face step and the coefficient package

* `s8_nf_identity_of_faces` (the face identity): a copy of the constant-`γ`
  `section3_neumann_form_identity_of_faces` with the variable coefficients; the only Robin-specific step,
  `section3_robin_c1_tests`, is replaced by the hypothesis `s8_nf_c1_tests_statement`.
* `s8_neumann_form_of_identity` (the final assembly): copy of `section3_neumann_form_of_identity` with the coefficient package
  `s8_neumann_form_coefficients` and the proved theorems `section3_face_integral`,
  `section3_trace_fibre_endpoints` (γ-free).
* `s8_neumann_form_of_nodes`: the Neumann form identity contract from the two remaining sub-contracts. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

/-- The variable Neumann-form identity from the C¹-test extension and the face step. -/
theorem s8_nf_identity_of_faces (hc1 : s8_nf_c1_tests_statement)
    (hfaces : s8_nf_faces_statement) :
    s8_nf_identity_statement := by
  intro n hn β γ₀ Λ R c₁ c₂ ε hβ hγ₀ hR hc₁ hc₂ hε a Q h hg W hb hl hW Γ g u hΓ hgH hsol hP3a hP3b
    ξ hξ r hlegal T Ψ P w Dw ζ hζ hζc hζs
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, ψ x =
      if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hF : ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
        r ^ (n - 2) * ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
            w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)) -
          (∫ z in P, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
            s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z) -
          ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) :=
    hfaces n hn β γ₀ Λ R c₁ c₂ ε hβ hγ₀ hR hc₁ hc₂ hε a Q h hg W hb hl hW Γ g u hΓ hgH hsol
      hP3a hP3b ξ hξ hlegal ζ hζ hζc hζs ψ hψ
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨hr, -, -, -, hball, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  obtain ⟨hψ1, hψc, hcollar, hψζ, hψ0⟩ :=
    section3NF_test_transfer hn hε hr hc₁ hc₂ hg a Q hlegal hball ζ hζ1 hζc hζs ψ hψ
  obtain ⟨-, -, hid⟩ := hc1 n hn W hb hl a Q ε R Γ h g u hsol ψ hψ1 hψc
    hcollar
  have hbij := section3LocalChartMap_bijOn hn hε hr hc₁ hg a Q (ρ := 2) hball
  have hbulk : (∫ x in section3GapSet Set.univ a Q ε R h ξ (2 * r),
      (fderiv ℝ ψ x) (u.val.snd x)) =
      r ^ (n - 2) * ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z)) :=
    section3NF_bulk_change hn hε hr hR hc₁ hc₂ hκ₁ hg a Q hball htwo _ hbij ψ ζ
      (fun z _ => (hψ1.differentiable one_ne_zero) _) hψζ u.val.snd
  have hGW : section3GapSet Set.univ a Q ε R h ξ (2 * r) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]; exact section3_neumann_form_gap_subset a Q ε R h ξ _
  have hWG : (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x in section3GapSet Set.univ a Q ε R h ξ (2 * r), (fderiv ℝ ψ x) (u.val.snd x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet hGW
      fun x hx => ?_
    have hxW : x ∈ section3GapSet Set.univ a Q ε R h 0 R := by rw [← hW]; exact hx.1
    have hx2 : 2 * r ≤ ‖(Q (x - a)).fst - ξ‖ := by
      by_contra hlt
      rw [not_le] at hlt
      apply hx.2
      simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero] at hxW ⊢
      exact ⟨hxW.1, hxW.2.1, hxW.2.2.1, hlt⟩
    rw [hψ0 x hx2]
    rfl
  have hr2 : 0 < r ^ (n - 2) := pow_pos hr _
  have e1 : (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    hid
  have key : r ^ (n - 2) *
      ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)) -
        ∫ z in P, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
          s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z) = 0 := by
    linear_combination e1 - hWG - hbulk - hF
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hr2.ne')

/-- The Neumann form identity from the coefficient package and the face identity. -/
theorem s8_neumann_form_of_identity (hid : s8_nf_identity_statement) :
    s8_neumann_form_statement := by
  intro n hn β hβ0 hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨ν, K, hν, hK, hcoef⟩ :=
    s8_neumann_form_coefficients n β hβ0 hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨ν, K, hν, hK, ?_⟩
  intro ε hε a Q h hg W hb hl hW Γ g u hΓ hgH hsol ξ hξ r hlegal T Ψ P w Dw D
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    hcoef ε hε Q h hg Γ g hΓ hgH ξ hξ hlegal
  refine ⟨section3NFCoeffA ε h Q ξ r, s8NFDrift Γ h Q ξ r,
    fun z => -s8NFDrift Γ h Q ξ r z, s8NFFlux Γ h g Q ξ r,
    s8NFZeroth Γ h Q ξ r, s8NFSource Γ h g Q ξ r,
    section3_neumann_form_h1 hn hR hc₁ hc₂ hε a Q h hg W hW u ξ hξ hlegal,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  exact hid n hn β γ₀ Λ R c₁ c₂ ε hβ0 hγ₀ hR hc₁ hc₂ hε a Q h hg W hb hl hW Γ g u hΓ hgH hsol
    (fun i => section3_face_integral n a Q ε R c₁ c₂ hε hc₁ h hg W hW i)
    (section3_trace_fibre_endpoints n hn ε R c₁ c₂ hε hR hc₁ hc₂ h hg a Q W hb hl hW u) ξ hξ hlegal

/-- The Neumann form identity from the two remaining sub-contracts (`C¹` tests and faces). -/
theorem s8_neumann_form_of_nodes (hc1 : s8_nf_c1_tests_statement)
    (hfaces : s8_nf_faces_statement) : s8_neumann_form_statement :=
  s8_neumann_form_of_identity (s8_nf_identity_of_faces hc1 hfaces)

end PaperFormalization.Internal

end
