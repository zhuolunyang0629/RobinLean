module

public import PaperFormalization.Internal.Section3MeanControlArith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: estimates on a legal patch

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The tangential test term on a legal patch, bounded by the fibre oscillation integral and
the vertical derivative. -/
theorem section3MC_patch_volume {n : ℕ} {ε R c₁ c₂ r κ₁ κ₂ M₁ M₂ Sr m : ℝ} (hn : 2 ≤ n)
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : 0 < r) (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 ≤ κ₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) {ξ : E (n - 1)}
    (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.closedBall ξ (r / 2))
    (hφM₁ : ∀ t w, |fderiv ℝ φ t w| ≤ M₁ / r * ‖w‖)
    (hφM₂ : ∀ t w, |fderiv ℝ (fun t => fderiv ℝ φ t w) t w| ≤ M₂ / r ^ 2 * ‖w‖ ^ 2)
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))]
      u.val.fst)
    (hS : ∀ x ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r),
      |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ Sr)
    (hint : Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x))
      (volume.restrict (W : Set (E n)))) :
    ENNReal.ofReal |∫ x in (W : Set (E n)),
        fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x)| ≤
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε)) *
        ∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
          (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * Sr *
        (volume (Metric.ball ξ r)).toReal) := by
  obtain ⟨hN₂open, -, hP2, hXN⟩ := section3MC_patch_ae hn hε hR hc₁ hc₂ h hgeom a Q W hW u
    hball2 hv hvu
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  have hXN' : ∀ z ∈ Ioo (-ε) ε, ∀ t ∈ Metric.ball ξ (2 * r), a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) ∈
        section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) := by
    intro z hz t ht
    rw [← section3C1FlatteningMap_fibre]
    exact hXN t ht z hz
  have hφs2 : tsupport φ ⊆ Metric.ball ξ (2 * r) :=
    hφs.trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨hFi, hVOL⟩ := section3MC_volume_identity hn hε hR hc₁ hc₂ h hgeom a Q W hW u hφ
    hφs2 hv hvu hint
  have hVb := section3MC_volume_bound (m := m) (κ₂ := κ₂) hε hr hc₂ h hgeom a Q hball2 hnorm
    (fun t ht => ⟨le_trans (mul_nonneg hκ₁.le (sq_nonneg r)) (hthick t ht).1, (hthick t ht).2⟩)
    hφ hφc hφs hφM₁ hφM₂ hM₁0 hM₂0 hκ₂ hN₂open hv hXN' hS hFi
  beta_reduce at hVb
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
  have hmemB : ∀ᵐ p ∂(volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)),
      p ∈ Metric.ball ξ r ×ˢ Ioo (-ε) ε := by
    rw [hmeasB]
    exact ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)
  have hΛeq : ∫⁻ p, ENNReal.ofReal |v (a + Q.symm (WithLp.toLp 2 (p.1, -ε / 2 + h 1 p.1 +
      (ε + h 0 p.1 - h 1 p.1) * (p.2 + ε) / (2 * ε)))) - m|
        ∂((volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε))) =
      ∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
        (Q.symm (WithLp.toLp 2 p))) - m|
          ∂((volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.absolutelyContinuous_of_le hle).ae_le hP2, hmemB] with p hp hpm
    have hfib := section3C1FlatteningMap_fibre ε h a Q p.1 p.2
    have hN := hXN p.1 (hB2 hpm.1) p.2 hpm.2
    simp only [Prod.mk.eta] at hfib hN
    rw [hfib] at hp hN
    rw [hfib, hp hN]
  rw [hΛeq] at hVb
  rw [hVOL]
  exact hVb

/-- The Robin face terms on a legal patch, controlled by the fibre oscillation integral. -/
theorem section3MC_patch_face {n : ℕ} {ε R c₁ c₂ r κ₁ κ₂ Sr m Gr : ℝ} (hn : 2 ≤ n)
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr : 0 < r) (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 ≤ κ₂) (hSr0 : 0 ≤ Sr) (hGr : 0 ≤ Gr) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) (g : Fin 2 → E (n - 1) → ℝ)
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R)) {ξ : E (n - 1)}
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
        (Section2.boundary_trace n hn W hb hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          g i t) * φ t * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
      (m - (g 0 0 + g 1 0) / 2) * ∫ t in Metric.ball 0 R,
        φ t * (Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
          Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2))| ≤
      ENNReal.ofReal ((1 + c₂) / ε) *
        ∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
          (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal ((2 * (1 + c₂) * κ₂ * r ^ 2 * Sr + 5 * c₂ * r * |g 0 0 - g 1 0| +
        (1 + c₂) * Gr) * (volume (Metric.ball ξ r)).toReal) := by
  obtain ⟨-, hP1, -, hXN⟩ := section3MC_patch_ae hn hε hR hc₁ hc₂ h hgeom a Q W hW u
    hball2 hv hvu
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  have hW' : (W : Set (E n)) = section3GapSet Set.univ a Q ε R h 0 R := hW
  have hC1 := section3C1_graph_contDiffOn h hgeom
  have hvert := section3MC_vertical_bound (Sr := Sr) hε hc₁ h hgeom a Q hball hP1 hS
    (fun t ht z hz => hXN t (hB2 ht) z hz)
    (fun t ht => le_trans (mul_nonneg hκ₁.le (sq_nonneg r)) (hthick t (hB2 ht)).1)
  have htrace := section3MC_trace_average hn hε hR hc₁ hc₂ h hgeom a Q W hb hl hW u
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
  have hDc : ∀ i : Fin 2, ContinuousOn (fun t => ‖fderiv ℝ (h i) t‖) (Metric.ball 0 R) := by
    intro i
    fin_cases i
    · exact (hC1.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
    · exact (hC1.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E (n - 1)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hface := section3MC_face_core (m := m) (κ₂ := κ₂) (S := Sr) (Gr := Gr) hε hc₂ hr hSr0
    hκ₂ hGr hball
    (fun i t => Section2.boundary_trace n hn W hb hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))
    g (fun i t => ‖fderiv ℝ (h i) t‖)
    (fun p => u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
    (fun t => ε + h 0 t - h 1 t)
    (fun t => ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (Q.symm (WithLp.toLp 2 (t, z))))
            (u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q
              (Q.symm (WithLp.toLp 2 (t, z))))))).snd|)
    φ hφ.continuous hφc hφs hφ01 hDc
    (fun i t ht => ⟨norm_nonneg _, section3_graph_deriv_norm_le hgeom hc₂ i ht⟩)
    (fun i t ht => (section3_graph_deriv_at_le hgeom hc₂ i (hball ht)).trans
      (mul_le_mul_of_nonneg_left (hnorm t ht) hc₂.le))
    hgc
    (fun i => (section3C1_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hgeom W hb hl hW' u
      i).integrable (by norm_num))
    hG (fun t ht => (hthick t (hB2 ht)).2) htrace hvert hUm
  beta_reduce at hface
  exact hface

end PaperFormalization.Internal
