module

public import PaperFormalization.Internal.Section8MCFaceInt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): face estimate on a patch `B(ξ, 2r) ⊆ B(0, R)`

The Robin face terms with weights `1/Γᵢ(t)`, minus `(m - cΓ)` times the weighted normalizing
integral, controlled by the fibre oscillation integral.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The weighted Robin face terms on a patch `B(ξ, 2r) ⊆ B(0, R)`, controlled by the fibre oscillation integral. -/
theorem s8MC_patch_face {n : ℕ} {ε R c₁ c₂ r κ₁ κ₂ Sr m Gr γ₀ Λ b k₁ k₂ : ℝ} (hn : 2 ≤ n)
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : 0 < r) (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 ≤ κ₂) (hSr0 : 0 ≤ Sr) (hGr : 0 ≤ Gr) (hγ₀ : 0 < γ₀)
    (hbdef : b = (5 * Λ + 4 * R) / γ₀) (hk₁ : k₁ = (1 + c₂) / γ₀)
    (hk₂ : k₂ = (2 * b * (1 + c₂) + 5 * c₂) / (2 * γ₀))
    (hrR : r ≤ R / 2) (hε16 : ε ≤ 16 * r ^ 2) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hbd : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) (g : Fin 2 → E (n - 1) → ℝ)
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R)) (Γ : Fin 2 → E (n - 1) → ℝ)
    (hbond : A52.s8FaceBonding R γ₀ Λ Γ) {ξ : E (n - 1)}
    (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball ξ r) (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (hG : ∀ t ∈ Metric.ball ξ r, |g 0 0 - g 0 t| + |g 1 0 - g 1 t| ≤ Gr)
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))]
      u.val.fst)
    (hS : ∀ x ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r),
      |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ Sr) :
    ENNReal.ofReal |(∑ i : Fin 2, ∫ t in Metric.ball 0 R,
        (Γ i t)⁻¹ * ((Section2.boundary_trace n hn W hbd hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          g i t) * φ t) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
      (m - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) *
        ∫ t in Metric.ball 0 R,
        φ t * ((Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
          (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2))| ≤
      ENNReal.ofReal (k₁ / ε) *
        ∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
          (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal ((2 * k₁ * κ₂ * r ^ 2 * Sr + (k₂ * (r * |g 0 0 - g 1 0|) + k₁ * Gr)) *
        (volume (Metric.ball ξ r)).toReal) := by
  obtain ⟨-, hP1, -, hXN⟩ := section3MC_patch_ae hn hε hR hc₁ hc₂ h hgeom a Q W hW u
    hball2 hv hvu
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  have hW' : (W : Set (E n)) = section3GapSet Set.univ a Q ε R h 0 R := hW
  have hvert := section3MC_vertical_bound (Sr := Sr) hε hc₁ h hgeom a Q hball hP1 hS
    (fun t ht z hz => hXN t (hB2 ht) z hz)
    (fun t ht => le_trans (mul_nonneg hκ₁.le (sq_nonneg r)) (hthick t (hB2 ht)).1)
  have htrace := section3MC_trace_average hn hε hR hc₁ hc₂ h hgeom a Q W hbd hl hW u
  have hmeasB : (volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)) =
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
        (Metric.ball ξ r ×ˢ Ioo (-ε) ε) := Measure.prod_restrict _ _
  have hmeasR : (volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
      (volume.restrict (Ioo (-ε) ε)) = ((volume : Measure (E (n - 1))).prod
        (volume : Measure ℝ)).restrict (Metric.ball 0 R ×ˢ Ioo (-ε) ε) :=
    Measure.prod_restrict _ _
  have hle : (volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)) ≤
      (volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod (volume.restrict (Ioo (-ε) ε)) := by
    rw [hmeasB, hmeasR]
    exact Measure.restrict_mono (Set.prod_mono hball le_rfl) le_rfl
  have hUm : AEMeasurable (fun p : E (n - 1) × ℝ =>
      ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
        (Q.symm (WithLp.toLp 2 p))) - m|)
      ((volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε))) := by
    let Y : TopologicalSpace.Opens (E n) :=
      ⟨section4FlatteningY Q ε R, section4FlatteningY_isOpen Q⟩
    have hW'' : (W : Set (E n)) = section4FlatteningW a Q ε R (h 0) (h 1) :=
      hW.trans (section3C1_flatteningW_eq a Q ε R h).symm
    have hdata := section3C1_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW'' rfl u
    have hmp := hdata.1.comp_measurePreserving (section4_fibreChart_measurePreserving Q R ε)
    exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (measurable_id.sub_const m))).comp_aemeasurable
        (hmp.aestronglyMeasurable.mono_measure hle).aemeasurable
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E (n - 1)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hsplit := s8MC_face_integral_eq (m := m) hn hε hR hc₁ hc₂ hγ₀ h hgeom a Q W hbd hl hW u g
    hgc Γ hbond hball hφ hφc hφs hφ01
  rw [hsplit]
  have h0R : (0 : E (n - 1)) ∈ Metric.ball (0 : E (n - 1)) R := Metric.mem_ball_self hR
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hγ₀ (((hbond 0).1 0 h0R).1.trans ((hbond 0).1 0 h0R).2)
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hk1 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk2 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hface := section8MC_face_core (m := m) (κ₂ := κ₂) (S := Sr) (r := r) (ε := ε) (R := R)
    (k := k₁) (C₀ := k₂ * (r * |g 0 0 - g 1 0|) + k₁ * Gr)
    hε hr hk1 (by positivity) hSr0 hκ₂ hball
    (fun i t => Section2.boundary_trace n hn W hbd hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))
    (fun p => u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
    (fun t => ε + h 0 t - h 1 t)
    (fun t => ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (Q.symm (WithLp.toLp 2 (t, z))))
            (u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q
              (Q.symm (WithLp.toLp 2 (t, z))))))).snd|)
    (s8MCFaceP ε h (fun (i : Fin 2) (t : E (n - 1)) => Section2.boundary_trace n hn W hbd hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))) g Γ φ m)
    (fun t ht => s8MC_face_P_bound hε hR hc₂ hγ₀ hr hbdef hk₁ hk₂ hrR hε16 h hgeom _ g Γ hbond hball
      hnorm hφ01 hG ht)
    (fun t ht => by
      have : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun h' => ht (hφs h'))
      simp [s8MCFaceP, this])
    (fun t ht => (hthick t (hB2 ht)).2) htrace hvert hUm
  exact hface

end PaperFormalization.Internal

end
