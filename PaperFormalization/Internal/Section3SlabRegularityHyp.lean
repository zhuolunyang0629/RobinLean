module

public import PaperFormalization.Internal.Section3SlabRegularityCoeff
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # X2: the slab hypotheses, measurability of folded coefficients, folded flux -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabMeasCoeff

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

theorem section3_slab_foldA_aesm {r m H : ℝ} (hr : 0 < r)
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA : ContinuousOn A (section3ReflBox Q 2 0 r)) :
    AEStronglyMeasurable (section3SlabFoldA Q r m A) (volume.restrict (section3ReflBox Q 2 0 H)) := by
  refine section3_slab_aesm_column Q hr _
    (fun k y => ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      ((A y).comp ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) (fun k => ?_) ?_
  · exact (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).aestronglyMeasurable
      (section3_refl_isOpen_box Q 2 0 r).measurableSet
  · intro M k y hy
    obtain ⟨h1, h2⟩ := section3_slab_layer_fold Q hr M k hy
    have hmem : section3ReflFold Q r (section3ReflLayerMap Q r M k y) ∈ section3ReflBox Q 2 0 r :=
      by rw [h1]; exact hy
    ext1 v
    rw [section3_slab_foldA_apply Q hmem, h1, h2, h2]
    rfl

theorem section3_slab_foldV_aesm {r H : ℝ} (hr : 0 < r)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hB : AEStronglyMeasurable B (volume.restrict (section3ReflBox Q 2 0 r))) :
    AEStronglyMeasurable (section3SlabFoldV Q r B) (volume.restrict (section3ReflBox Q 2 0 H)) := by
  refine section3_slab_aesm_column Q hr _ (fun k y => section3ReflIso Q k (B y)) (fun k => ?_) ?_
  · exact (section3ReflIso Q k).continuous.comp_aestronglyMeasurable hB
  · intro M k y hy
    obtain ⟨h1, h2⟩ := section3_slab_layer_fold Q hr M k hy
    have hmem : section3ReflFold Q r (section3ReflLayerMap Q r M k y) ∈ section3ReflBox Q 2 0 r :=
      by rw [h1]; exact hy
    rw [section3SlabFoldV, if_pos hmem, h1, h2]

theorem section3_slab_foldS_aesm {r H : ℝ} (hr : 0 < r) {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (section3ReflBox Q 2 0 r))) :
    AEStronglyMeasurable (section3SlabFoldS Q r c) (volume.restrict (section3ReflBox Q 2 0 H)) := by
  refine section3_slab_aesm_column Q hr _ (fun _ y => c y) (fun _ => hc) ?_
  intro M k y hy
  obtain ⟨h1, -⟩ := section3_slab_layer_fold Q hr M k hy
  have hmem : section3ReflFold Q r (section3ReflLayerMap Q r M k y) ∈ section3ReflBox Q 2 0 r :=
    by rw [h1]; exact hy
  rw [section3SlabFoldS, if_pos hmem, h1]

end SlabMeasCoeff

section SlabHyp

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]

/-- The hypotheses of X2 on the slab `{‖z'‖ < 2, |z_n| < r}`, with the data size `D` real. -/
structure Section3SlabHyp (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ)) (β : ℝ≥0)
    (ν K r D : ℝ) (Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  hP : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q 2 0 r
  weak : Sobolev.has_weak_gradient_on Pₒ w Dw
  w_L2 : MemLp w 2 (volume.restrict (section3ReflBox Q 2 0 r))
  Dw_L2 : MemLp Dw 2 (volume.restrict (section3ReflBox Q 2 0 r))
  A_cont : ContinuousOn A (section3ReflBox Q 2 0 r)
  B_cont : ContinuousOn B (section3ReflBox Q 2 0 r)
  F_cont : ContinuousOn F (section3ReflBox Q 2 0 r)
  b_meas : AEStronglyMeasurable b (volume.restrict (section3ReflBox Q 2 0 r))
  c_meas : AEStronglyMeasurable c (volume.restrict (section3ReflBox Q 2 0 r))
  f_meas : AEStronglyMeasurable f (volume.restrict (section3ReflBox Q 2 0 r))
  A_bd : ∀ z ∈ section3ReflBox Q 2 0 r, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v
  B_bd : ∀ z ∈ section3ReflBox Q 2 0 r, ‖B z‖ ≤ K ∧ ‖b z‖ ≤ K ∧ |c z| ≤ K
  lip : ∀ z ∈ section3ReflBox Q 2 0 r, ∀ y ∈ section3ReflBox Q 2 0 r,
    ‖A z - A y‖ ≤ K * ‖z - y‖ ∧ ‖B z - B y‖ ≤ K * ‖z - y‖
  F_bd : ∀ z ∈ section3ReflBox Q 2 0 r, ‖F z‖ ≤ K * D ∧ |f z| ≤ K * D
  F_hol : ∀ z ∈ section3ReflBox Q 2 0 r, ∀ y ∈ section3ReflBox Q 2 0 r,
    ‖F z - F y‖ ≤ K * D * dist z y ^ (β : ℝ)
  eqn : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
    HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
    ∫ z in section3ReflBox Q 2 0 r, (fderiv ℝ ζ z) (A z (Dw z) + w z • B z - F z) =
      ∫ z in section3ReflBox Q 2 0 r, (inner ℝ (b z) (Dw z) + c z * w z - f z) * ζ z

variable {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ)} {β : ℝ≥0} {ν K r D : ℝ}
  {Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
  {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
  {B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c f : EuclideanSpace ℝ (Fin n) → ℝ}

theorem Section3SlabHyp.flux_memLp (h : Section3SlabHyp Q β ν K r D Pₒ w Dw A B b F c f)
    (hr : 0 < r) :
    MemLp (fun z => A z (Dw z) + w z • B z - F z) 2
      (volume.restrict (section3ReflBox Q 2 0 r)) := by
  have hPm : MeasurableSet (section3ReflBox Q 2 0 r) :=
    (section3_refl_isOpen_box Q 2 0 r).measurableSet
  have : IsFiniteMeasure (volume.restrict (section3ReflBox Q 2 0 r)) :=
    isFiniteMeasure_restrict.mpr (section3_refl_box_volume_lt_top Q hr).ne
  have hAm := h.A_cont.aestronglyMeasurable (μ := volume) hPm
  have hBm := h.B_cont.aestronglyMeasurable (μ := volume) hPm
  have hFm := h.F_cont.aestronglyMeasurable (μ := volume) hPm
  have hAD : MemLp (fun z => A z (Dw z)) 2 (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_le_mul (c := K) h.Dw_L2
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hAm.prodMk h.Dw_L2.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.A_bd z hz).1 (norm_nonneg _))
  have hwB : MemLp (fun z => w z • B z) 2 (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_le_mul (c := K) h.w_L2 (h.w_L2.aestronglyMeasurable.smul hBm) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.B_bd z hz).1 (norm_nonneg _)
  have hF : MemLp F 2 (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_bound hFm (K * D) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    exact (h.F_bd z hz).1
  exact (hAD.add hwB).sub hF

theorem Section3SlabHyp.source_memLp (h : Section3SlabHyp Q β ν K r D Pₒ w Dw A B b F c f)
    (hr : 0 < r) :
    MemLp (fun z => inner ℝ (b z) (Dw z) + c z * w z - f z) 2
      (volume.restrict (section3ReflBox Q 2 0 r)) := by
  have hPm : MeasurableSet (section3ReflBox Q 2 0 r) :=
    (section3_refl_isOpen_box Q 2 0 r).measurableSet
  have : IsFiniteMeasure (volume.restrict (section3ReflBox Q 2 0 r)) :=
    isFiniteMeasure_restrict.mpr (section3_refl_box_volume_lt_top Q hr).ne
  have hbD : MemLp (fun z => inner ℝ (b z) (Dw z)) 2
      (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_le_mul (c := K) h.Dw_L2 (h.b_meas.inner h.Dw_L2.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.B_bd z hz).2.1 (norm_nonneg _))
  have hcw : MemLp (fun z => c z * w z) 2 (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_le_mul (c := K) h.w_L2 (h.c_meas.mul h.w_L2.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    rw [norm_mul, Real.norm_eq_abs (c z)]
    exact mul_le_mul_of_nonneg_right (h.B_bd z hz).2.2 (norm_nonneg _)
  have hf : MemLp f 2 (volume.restrict (section3ReflBox Q 2 0 r)) := by
    refine MemLp.of_bound h.f_meas (K * D) ?_
    filter_upwards [ae_restrict_mem hPm] with z hz
    rw [Real.norm_eq_abs]
    exact (h.F_bd z hz).2
  exact (hbD.add hcw).sub hf

end SlabHyp

section SlabBall

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

theorem section3_slab_fold_flux {r m : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B F Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r) :
    section3SlabFoldA Q r m A z (section3SlabIso Q r z (Dw (section3ReflFold Q r z))) +
        w (section3ReflFold Q r z) • section3SlabFoldV Q r B z - section3SlabFoldV Q r F z =
      section3SlabIso Q r z (A (section3ReflFold Q r z) (Dw (section3ReflFold Q r z)) +
        w (section3ReflFold Q r z) • B (section3ReflFold Q r z) - F (section3ReflFold Q r z)) := by
  rw [section3_slab_foldA_apply Q hz, section3_slab_slabIso_iso, section3SlabFoldV,
    section3SlabFoldV, if_pos hz, if_pos hz, map_sub, map_add, map_smul]

theorem section3_slab_fold_source {r : ℝ} {b Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f w : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r) :
    inner ℝ (section3SlabFoldV Q r b z) (section3SlabIso Q r z (Dw (section3ReflFold Q r z))) +
        section3SlabFoldS Q r c z * w (section3ReflFold Q r z) - section3SlabFoldS Q r f z =
      inner ℝ (b (section3ReflFold Q r z)) (Dw (section3ReflFold Q r z)) +
        c (section3ReflFold Q r z) * w (section3ReflFold Q r z) - f (section3ReflFold Q r z) := by
  rw [section3SlabFoldV, section3SlabFoldS, section3SlabFoldS, if_pos hz, if_pos hz, if_pos hz,
    LinearIsometryEquiv.inner_map_map]

end SlabBall

end PaperFormalization.Internal

end
