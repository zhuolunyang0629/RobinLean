module

public import PaperFormalization.Internal.Section3MeanControlGap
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

/-! # Section 3 mean control: a.e. transfer and traces on fibres

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- A.e. statements on the gap pull back to a.e. statements on the product fibre chart. -/
theorem section3MC_ae_transfer {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    {P : E n → Prop} (hP : ∀ᵐ x ∂volume.restrict (W : Set (E n)), P x) :
    ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
        (volume.restrict (Ioo (-ε) ε)),
      P (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))) := by
  let Y : TopologicalSpace.Opens (E n) := ⟨section4FlatteningY Q ε R, section4FlatteningY_isOpen Q⟩
  have hW' : (W : Set (E n)) = section4FlatteningW a Q ε R (h 0) (h 1) :=
    hW.trans (section3C1_flatteningW_eq a Q ε R h).symm
  obtain ⟨C, hC⟩ := exists_section3C1_anchor_map_volume_le_smul hn hε hR hc₁ hc₂ h hgeom a Q
    W Y hW' rfl
  have hX : AEMeasurable (section4FlatteningMap ε (h 0) (h 1) a Q)
      (volume.restrict (Y : Set (E n))) :=
    (section3C1_anchor_map_contDiffOn h hgeom a Q).continuousOn.aemeasurable
      (section4FlatteningY_isOpen Q).measurableSet
  have hY : ∀ᵐ y ∂volume.restrict (Y : Set (E n)),
      P (section4FlatteningMap ε (h 0) (h 1) a Q y) :=
    ae_of_ae_map hX ((Measure.absolutelyContinuous_of_le_smul hC).ae_le hP)
  exact (section4_fibreChart_measurePreserving Q R ε).quasiMeasurePreserving.ae hY

/-- Traces are within the vertical-derivative oscillation of the fibre average (a.e. `t`). -/
theorem section3MC_trace_average {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n)) (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) :
    let X := section4FlatteningMap ε (h 0) (h 1) a Q
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      IntegrableOn (fun z => u.val.fst (X (Q.symm (WithLp.toLp 2 (t, z))))) (Ioo (-ε) ε) ∧
      ∀ i : Fin 2,
        |Section2.boundary_trace n hn W hb hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, u.val.fst (X (Q.symm (WithLp.toLp 2 (t, z))))| ≤
        ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ X (Q.symm (WithLp.toLp 2 (t, z))))
            (u.val.snd (X (Q.symm (WithLp.toLp 2 (t, z))))))).snd| := by
  intro X
  let Y : TopologicalSpace.Opens (E n) := ⟨section4FlatteningY Q ε R, section4FlatteningY_isOpen Q⟩
  have hW' : (W : Set (E n)) = section4FlatteningW a Q ε R (h 0) (h 1) :=
    hW.trans (section3C1_flatteningW_eq a Q ε R h).symm
  have hdata := section3C1_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW' rfl u
  have hrep := ae_continuous_fibre_representative_of_memLp Q hR hε
    (fun y => u.val.fst (X y))
    (fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y)))
    hdata.1 hdata.2.1 Y rfl hdata.2.2
  have hend := section3C1_trace_fibre_endpoints hn hε hR hc₁ hc₂ h hgeom a Q W Y hb hl hW' rfl u
  dsimp only at hend
  filter_upwards [hrep, hend] with t ht hte
  obtain ⟨_, w, hw, hwc, hFTC, hosc, _⟩ := ht
  have hends := hte w hw hwc hFTC
  have hint : IntegrableOn (fun z => u.val.fst (X (Q.symm (WithLp.toLp 2 (t, z)))))
      (Ioo (-ε) ε) := by
    have hwi : IntegrableOn w (Ioo (-ε) ε) :=
      (hwc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact hwi.congr_fun_ae hw
  have h0 : |Section2.boundary_trace n hn W hb hl u
        (a + Q.symm (WithLp.toLp 2 (t, ε / 2 + h 0 t))) -
      (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, u.val.fst (X (Q.symm (WithLp.toLp 2 (t, z))))| ≤
      ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ X (Q.symm (WithLp.toLp 2 (t, z))))
            (u.val.snd (X (Q.symm (WithLp.toLp 2 (t, z))))))).snd| := by
    have he := hends.1
    simp only [↓reduceIte] at he
    rw [← he]
    exact hosc ε ⟨by linarith, le_rfl⟩
  have h1 : |Section2.boundary_trace n hn W hb hl u
        (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t))) -
      (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, u.val.fst (X (Q.symm (WithLp.toLp 2 (t, z))))| ≤
      ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ X (Q.symm (WithLp.toLp 2 (t, z))))
            (u.val.snd (X (Q.symm (WithLp.toLp 2 (t, z))))))).snd| := by
    have he := hends.2
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at he
    rw [← he]
    exact hosc (-ε) ⟨le_rfl, by linarith⟩
  refine ⟨hint, fun i => ?_⟩
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem section3MC_test_contDiff {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x : E n => φ (Q (x - a)).fst) := by
  let A : E n →L[ℝ] E (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ContDiff ℝ ∞ (fun x : E n => A (x - a)) :=
    A.contDiff.comp (contDiff_id.sub contDiff_const)
  have heq : (fun x : E n => φ (Q (x - a)).fst) = fun x => φ (A (x - a)) := by
    funext x
    simp [A]
  rw [heq]
  exact hφ.comp hA

end PaperFormalization.Internal
