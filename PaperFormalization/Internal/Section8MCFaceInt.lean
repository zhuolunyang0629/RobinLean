module

public import PaperFormalization.Internal.Section8MCPatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): face integrability and weight facts

Integrability of the weighted face integrands on `ball 0 R` and the pointwise facts about the
Robin weights `1/Γᵢ(t)` and the area factors on the patch.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The combined weighted face integrand (for the face traces `T`): the weighted face terms minus
`(m - cΓ)` times the weighted normalizing integrand. -/
@[expose] noncomputable def s8MCFaceP {d : ℕ} (ε : ℝ) (h T g Γ : Fin 2 → E d → ℝ) (φ : E d → ℝ) (m : ℝ)
    (t : E d) : ℝ :=
  ((Γ 0 t)⁻¹ * ((T 0 t - g 0 t) * φ t) * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
    (Γ 1 t)⁻¹ * ((T 1 t - g 1 t) * φ t) * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)) -
  (m - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) *
    (φ t * ((Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
      (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)))

/-- Integrability of the weighted face integrands. -/
theorem s8MC_face_integral_eq {n : ℕ} {ε R c₁ c₂ r γ₀ Λ m : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hbd : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) (g : Fin 2 → E (n - 1) → ℝ)
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R)) (Γ : Fin 2 → E (n - 1) → ℝ)
    (hbond : A52.s8FaceBonding R γ₀ Λ Γ) {ξ : E (n - 1)}
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball ξ r)
    (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) :
    (∑ i : Fin 2, ∫ t in Metric.ball 0 R,
        (Γ i t)⁻¹ * ((Section2.boundary_trace n hn W hbd hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          g i t) * φ t) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
      (m - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) *
        ∫ t in Metric.ball 0 R,
        φ t * ((Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
          (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)) =
      ∫ t in Metric.ball 0 R, s8MCFaceP ε h
        (fun (i : Fin 2) (t : E (n - 1)) => Section2.boundary_trace n hn W hbd hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))) g Γ φ m t := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E (n - 1)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hW' : (W : Set (E n)) = section3GapSet Set.univ a Q ε R h 0 R := hW
  have hC1 := section3C1_graph_contDiffOn h hgeom
  have hDc : ∀ i : Fin 2, ContinuousOn (fun t => ‖fderiv ℝ (h i) t‖) (Metric.ball 0 R) := by
    intro i
    fin_cases i
    · exact (hC1.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
    · exact (hC1.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
  have hΓ : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, γ₀ ≤ Γ i t ∧ Γ i t ≤ Λ :=
    fun i => (hbond i).1
  have hΓc : ∀ i, ContinuousOn (Γ i) (Metric.ball 0 R) := fun i => (hbond i).2.1.continuousOn
  have h0R : (0 : E (n - 1)) ∈ Metric.ball (0 : E (n - 1)) R := Metric.mem_ball_self hR
  have hwpos : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, 0 < Γ i t := fun i t ht =>
    lt_of_lt_of_le hγ₀ (hΓ i t ht).1
  have hwc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball 0 R) := fun i =>
    (hΓc i).inv₀ fun t ht => (hwpos i t ht).ne'
  have hsc (i : Fin 2) : ContinuousOn (fun t => Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
      (Metric.ball 0 R) := (continuousOn_const.add ((hDc i).pow 2)).sqrt
  have hDb : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, ‖fderiv ℝ (h i) t‖ ≤ c₂ :=
    fun i t ht => section3_graph_deriv_norm_le hgeom hc₂ i ht
  have hsb (i : Fin 2) (t : E (n - 1)) (ht : t ∈ Metric.ball 0 R) :
      1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) ∧
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) ≤ 1 + c₂ := by
    obtain ⟨l, u'⟩ := section3MC_sqrt_bounds (norm_nonneg (fderiv ℝ (h i) t))
    exact ⟨l, u'.trans (by linarith [hDb i t ht])⟩
  have hφU : tsupport φ ⊆ Metric.ball 0 R := hφs.trans hball
  have hws (i : Fin 2) : Integrable (fun t => φ t * ((Γ i t)⁻¹ *
      Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) (volume.restrict (Metric.ball (0 : E (n - 1)) R)) :=
    (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφ.continuous hφc hφU
      ((hwc i).mul (hsc i))).restrict
  have htrI : ∀ i, Integrable (fun t => Section2.boundary_trace n hn W hbd hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))
      (volume.restrict (Metric.ball 0 R)) := fun i =>
    (section3C1_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hgeom W hbd hl hW' u
      i).integrable (by norm_num)
  have hAi (i : Fin 2) : Integrable (fun t => (Γ i t)⁻¹ * ((Section2.boundary_trace n hn W hbd hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) *
        φ t) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
      (volume.restrict (Metric.ball (0 : E (n - 1)) R)) := by
    have e1 : Integrable (fun t => Section2.boundary_trace n hn W hbd hl u
        (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
        (φ t * ((Γ i t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))))
        (volume.restrict (Metric.ball (0 : E (n - 1)) R)) := by
      refine (htrI i).mul_bdd (hws i).aestronglyMeasurable (c := 1 * (γ₀⁻¹ * (1 + c₂))) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
      have h1 := hsb i t ht
      have h2 := hwpos i t ht
      have h3 : (Γ i t)⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ (hΓ i t ht).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 t).1,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul (hφ01 t).2 (mul_le_mul h3 h1.2 (by linarith) (by positivity))
        (by have := h2; positivity) zero_le_one
    have e2 : Integrable (fun t => g i t * (φ t * ((Γ i t)⁻¹ *
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)))) (volume.restrict (Metric.ball (0 : E (n - 1)) R)) := by
      refine (section3MC_integrable_mul_of_tsupport (U := Metric.ball (0 : E (n - 1)) R)
        Metric.isOpen_ball hφ.continuous hφc hφU ((hgc i).mul ((hwc i).mul (hsc i)))).restrict.congr
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.mul_apply]
      ring
    exact (e1.sub e2).congr (Filter.Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have hΦI : Integrable (fun t => φ t * ((Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
      (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)))
      (volume.restrict (Metric.ball (0 : E (n - 1)) R)) :=
    ((hws 0).add (hws 1)).congr (Filter.Eventually.of_forall fun t => by
      simp only [Pi.add_apply]; ring)
  have e := s8MC_integral_split (c := m - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) /
    (ε + Γ 0 0 + Γ 1 0)) (hAi 0) (hAi 1) hΦI
  simpa only [s8MCFaceP, Fin.sum_univ_two] using e.symm

/-- Pointwise facts about the Robin weights and area factors on the patch. -/
theorem s8MC_face_weight_facts {n : ℕ} {ε R c₁ c₂ r γ₀ Λ b : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀) (hr : 0 < r) (hbdef : b = (5 * Λ + 4 * R) / γ₀)
    (hrR : r ≤ R / 2) (hε16 : ε ≤ 16 * r ^ 2) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (Γ : Fin 2 → E (n - 1) → ℝ)
    (hbond : A52.s8FaceBonding R γ₀ Λ Γ) {ξ : E (n - 1)}
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    {t : E (n - 1)} (ht : t ∈ Metric.ball ξ r) :
    (∀ i : Fin 2, |(Γ i 0 + ε / 2) * (Γ i t)⁻¹ - 1| ≤ b * r) ∧
    (∀ i : Fin 2, 0 ≤ (Γ i t)⁻¹ ∧ (Γ i t)⁻¹ ≤ γ₀⁻¹) ∧
    (1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) ∧
      Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) ≤ 1 + c₂) ∧
    (1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2) ∧
      Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2) ≤ 1 + c₂) ∧
    |Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)| ≤
      5 * c₂ * r ∧
    2 * γ₀ ≤ (Γ 0 0 + ε / 2) + (Γ 1 0 + ε / 2) := by
  subst hbdef
  have hΓ : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, γ₀ ≤ Γ i t ∧ Γ i t ≤ Λ :=
    fun i => (hbond i).1
  have hΓlip : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, |Γ i t - Γ i 0| ≤ Λ * ‖t‖ :=
    fun i t ht => s8MC_bond_lip hR (hbond i).2.1 (hbond i).2.2.1 ht
  have h0R : (0 : E (n - 1)) ∈ Metric.ball (0 : E (n - 1)) R := Metric.mem_ball_self hR
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hγ₀ ((hΓ 0 0 h0R).1.trans (hΓ 0 0 h0R).2)
  have ht0 : t ∈ Metric.ball (0 : E (n - 1)) R := hball ht
  have hDb : ∀ i, ∀ t ∈ Metric.ball (0 : E (n - 1)) R, ‖fderiv ℝ (h i) t‖ ≤ c₂ :=
    fun i t ht => section3_graph_deriv_norm_le hgeom hc₂ i ht
  have hDr : ∀ i, ∀ t ∈ Metric.ball ξ r, ‖fderiv ℝ (h i) t‖ ≤ c₂ * (5 * r) :=
    fun i t ht => (section3_graph_deriv_at_le hgeom hc₂ i (hball ht)).trans
      (mul_le_mul_of_nonneg_left (hnorm t ht) hc₂.le)
  have hsb (i : Fin 2) :
      1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) ∧
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) ≤ 1 + c₂ := by
    obtain ⟨l, u'⟩ := section3MC_sqrt_bounds (norm_nonneg (fderiv ℝ (h i) t))
    exact ⟨l, u'.trans (by linarith [hDb i t ht0])⟩
  refine ⟨fun i => ?_, fun i => ⟨inv_nonneg.mpr (lt_of_lt_of_le hγ₀ (hΓ i t ht0).1).le,
    inv_anti₀ hγ₀ (hΓ i t ht0).1⟩, hsb 0, hsb 1, ?_,
    by linarith [(hΓ 0 0 h0R).1, (hΓ 1 0 h0R).1]⟩
  · refine s8MC_weight_dev hγ₀ (hΓ i t ht0).1 hr hε hΛ0.le ?_ hε16 hrR
    rw [abs_sub_comm]
    exact (hΓlip i t ht0).trans (mul_le_mul_of_nonneg_left (hnorm t ht) hΛ0.le)
  · obtain ⟨_, u0⟩ := section3MC_sqrt_bounds (norm_nonneg (fderiv ℝ (h 0) t))
    obtain ⟨_, u1⟩ := section3MC_sqrt_bounds (norm_nonneg (fderiv ℝ (h 1) t))
    have d0 := hDr 0 t ht
    have d1 := hDr 1 t ht
    rw [abs_le]
    constructor <;> nlinarith

/-- Pointwise bound of the combined weighted face integrand on the patch. -/
theorem s8MC_face_P_bound {n : ℕ} {ε R c₁ c₂ r γ₀ Λ b k₁ k₂ m Gr : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀) (hr : 0 < r)
    (hbdef : b = (5 * Λ + 4 * R) / γ₀) (hk₁ : k₁ = (1 + c₂) / γ₀)
    (hk₂ : k₂ = (2 * b * (1 + c₂) + 5 * c₂) / (2 * γ₀))
    (hrR : r ≤ R / 2) (hε16 : ε ≤ 16 * r ^ 2) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (T g Γ : Fin 2 → E (n - 1) → ℝ)
    (hbond : A52.s8FaceBonding R γ₀ Λ Γ) {ξ : E (n - 1)}
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    {φ : E (n - 1) → ℝ} (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (hG : ∀ t ∈ Metric.ball ξ r, |g 0 0 - g 0 t| + |g 1 0 - g 1 t| ≤ Gr)
    {t : E (n - 1)} (ht : t ∈ Metric.ball ξ r) :
    |s8MCFaceP ε h T g Γ φ m t| ≤
      k₁ * (|T 0 t - m| + |T 1 t - m|) + (k₂ * (r * |g 0 0 - g 1 0|) + k₁ * Gr) := by
  have h0R : (0 : E (n - 1)) ∈ Metric.ball (0 : E (n - 1)) R := Metric.mem_ball_self hR
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hγ₀ (((hbond 0).1 0 h0R).1.trans ((hbond 0).1 0 h0R).2)
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  obtain ⟨hdev, hw, hs0, hs1, hds, hq⟩ := s8MC_face_weight_facts hε hR hc₂ hγ₀ hr hbdef hrR hε16
    h hgeom Γ hbond hball hnorm ht
  have hpw := s8MC_face_pointwise (b := b) (Gr := Gr) (γ₀ := γ₀)
    (c₂ := c₂) (r := r) (m := m) (q0 := Γ 0 0 + ε / 2) (q1 := Γ 1 0 + ε / 2)
    (tr0 := T 0 t) (tr1 := T 1 t) (g0 := g 0 t) (g1 := g 1 t) (g00 := g 0 0) (g10 := g 1 0)
    (hφ01 t).1 (hφ01 t).2 hγ₀ hc₂.le hb0 hr.le hs0.1 hs0.2 hs1.1 hs1.2 hds
    (hw 0).1 (hw 0).2 (hw 1).1 (hw 1).2 (hdev 0) (hdev 1) hq (hG t ht)
  have hqq : Γ 0 0 + ε / 2 + (Γ 1 0 + ε / 2) = ε + Γ 0 0 + Γ 1 0 := by ring
  rw [hqq] at hpw
  subst hk₂ hk₁
  unfold s8MCFaceP
  calc _ ≤ _ := hpw
    _ = _ := by ring

end PaperFormalization.Internal

end
