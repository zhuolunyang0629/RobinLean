module

public import PaperFormalization.Internal.Section8MCBond
public import PaperFormalization.Internal.Section8MCFace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): tested identity and face estimate

The variable Robin identity tested with a tangential function, and the weighted face estimate on a
legal patch (centre `cΓ`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The variable Robin identity tested with a tangential function, faces as graph-parameter
integrals. -/
theorem s8MC_main_identity {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n)) (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (Γ g : Fin 2 → E (n - 1) → ℝ) (u : PaperFormalization.Sobolev.h1_subspace W)
    (hrob : A52.s8LocalSol n hn W hb hl a Q ε R Γ h g u)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφR : ∀ x : E n, ‖(Q (x - a)).fst‖ = R → φ (Q (x - a)).fst = 0) :
    Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x))
      (volume.restrict (W : Set (E n))) ∧
    (∫ x in (W : Set (E n)), fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x)) +
      ∑ i : Fin 2, ∫ t in Metric.ball 0 R,
        (Γ i t)⁻¹ * ((Section2.boundary_trace n hn W hb hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          g i t) * φ t) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) = 0 := by
  obtain ⟨hint, -, hid⟩ := hrob (fun x => φ (Q (x - a)).fst) (section3MC_test_contDiff a Q hφ)
    hφR
  refine ⟨hint, ?_⟩
  simp only [Fin.sum_univ_two] at hid
  rw [integral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom (W : Set (E n)) hW 0,
    integral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom (W : Set (E n)) hW 1] at hid
  simp only [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst] at hid
  rw [Fin.sum_univ_two]
  exact hid

/-- Lower bound of the weighted normalizing integral on the patch. -/
theorem s8MC_weighted_phi_lower {d : ℕ} {R Λ γ₀ X : ℝ} (hR : 0 < R) (hγ₀ : 0 < γ₀)
    (h : Fin 2 → E d → ℝ)
    (hDc : ∀ i : Fin 2, ContinuousOn (fun t => ‖fderiv ℝ (h i) t‖) (Metric.ball 0 R))
    (Γ : Fin 2 → E d → ℝ) (hbond : A52.s8FaceBonding R γ₀ Λ Γ) {φ : E d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ Metric.ball 0 R)
    (hφ0 : ∀ t, 0 ≤ φ t)
    (hΦ : X ≤ ∫ t in Metric.ball 0 R, φ t * (Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
      Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2))) :
    Λ⁻¹ * X ≤ ∫ t in Metric.ball 0 R,
      φ t * ((Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
        (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)) := by
  have h0R : (0 : E d) ∈ Metric.ball (0 : E d) R := Metric.mem_ball_self hR
  have hΓ : ∀ i, ∀ t ∈ Metric.ball (0 : E d) R, γ₀ ≤ Γ i t ∧ Γ i t ≤ Λ := fun i => (hbond i).1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hγ₀ ((hΓ 0 0 h0R).1.trans (hΓ 0 0 h0R).2)
  have hwpos : ∀ i, ∀ t ∈ Metric.ball (0 : E d) R, 0 < Γ i t := fun i t ht =>
    lt_of_lt_of_le hγ₀ (hΓ i t ht).1
  have hwc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball 0 R) := fun i =>
    (hbond i).2.1.continuousOn.inv₀ fun t ht => (hwpos i t ht).ne'
  have hsc (i : Fin 2) : ContinuousOn (fun t => Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
      (Metric.ball 0 R) := (continuousOn_const.add ((hDc i).pow 2)).sqrt
  refine s8MC_phi_weighted_lower (w₀ := fun t => (Γ 0 t)⁻¹) (w₁ := fun t => (Γ 1 t)⁻¹)
    (s₀ := fun t => Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2))
    (s₁ := fun t => Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)) hΛ0 ?_ ?_ (fun t _ => hφ0 t)
    (fun t _ => ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩)
    (fun t ht => ⟨inv_anti₀ (hwpos 0 t ht) (hΓ 0 t ht).2, inv_anti₀ (hwpos 1 t ht) (hΓ 1 t ht).2⟩)
    hΦ
  · exact (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφ hφc hφU
      (((hwc 0).mul (hsc 0)).add ((hwc 1).mul (hsc 1)))).integrableOn
  · exact (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφ hφc hφU
      ((hsc 0).add (hsc 1))).integrableOn

end PaperFormalization.Internal

end
