module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Conormal frame transport: the affine isometry `A ξ = p + L ξ`

`gt836V10FrameMap L p` (an `IsometryEquiv`), its derivative, smoothness, volume preservation,
`A⁻¹ B(p, ρ) = B(0, ρ)`, the pulled-back open set `gt836V10FrameOpens`, and a Hölder seminorm
comparison along `1`-Lipschitz reparametrisations. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- The affine isometry `ξ ↦ p + L ξ`. -/
noncomputable def gt836V10FrameMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun ξ := p + L ξ
  invFun x := L.symm (x - p)
  left_inv ξ := by simp
  right_inv x := by simp
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map]

section
variable {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
  (p : EuclideanSpace ℝ (Fin n))

theorem gt836V10FrameMap_apply (ξ : EuclideanSpace ℝ (Fin n)) :
    gt836V10FrameMap L p ξ = p + L ξ := rfl

theorem gt836V10FrameMap_symm_apply (x : EuclideanSpace ℝ (Fin n)) :
    (gt836V10FrameMap L p).symm x = L.symm (x - p) := rfl

theorem gt836V10FrameMap_hasFDerivAt (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gt836V10FrameMap L p)
      ((L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ξ :=
  ((L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt (x := ξ)).const_add p

theorem gt836V10FrameMap_symm_hasFDerivAt (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gt836V10FrameMap L p).symm
      ((L.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
  have h : ⇑(gt836V10FrameMap L p).symm = fun x => L.symm x - L.symm p :=
    funext fun x => by rw [gt836V10FrameMap_symm_apply, map_sub]
  rw [h]
  exact ((L.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt
    (x := x)).sub_const _

theorem gt836V10FrameMap_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k (gt836V10FrameMap L p) :=
  contDiff_const.add L.contDiff

theorem gt836V10FrameMap_symm_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (gt836V10FrameMap L p).symm :=
  L.symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem gt836V10FrameMap_measurePreserving :
    MeasurePreserving (gt836V10FrameMap L p) volume volume := by
  have h := (gt836V10FrameMap L p).measurePreserving_euclideanHausdorffMeasure n
  rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h

theorem gt836V10FrameMap_symm_measurePreserving :
    MeasurePreserving (gt836V10FrameMap L p).symm volume volume := by
  have h := (gt836V10FrameMap L p).symm.measurePreserving_euclideanHausdorffMeasure n
  rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h

theorem gt836V10FrameMap_preimage_ball (ρ : ℝ) :
    gt836V10FrameMap L p ⁻¹' Metric.ball p ρ = Metric.ball 0 ρ := by
  ext ξ
  simp only [Set.mem_preimage, Metric.mem_ball]
  have h0 : gt836V10FrameMap L p 0 = p := by simp [gt836V10FrameMap_apply]
  have h := (gt836V10FrameMap L p).dist_eq ξ 0
  rw [h0] at h
  rw [h]

/-- The pulled-back open set `A⁻¹ W`. -/
noncomputable def gt836V10FrameOpens (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨gt836V10FrameMap L p ⁻¹' W, W.isOpen.preimage (gt836V10FrameMap L p).continuous⟩

theorem gt836V10FrameOpens_coe (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) =
      gt836V10FrameMap L p ⁻¹' W := rfl

theorem gt836V10Frame_norm_le :
    ‖((L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
end

/-- Hölder seminorm comparison along a `1`-Lipschitz reparametrisation with pointwise
non-expanding values. -/
theorem gt836_v10_frame_eHolderNorm_le {X Z Y Y' : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Z] [PseudoEMetricSpace Y] [PseudoEMetricSpace Y'] (β : ℝ≥0)
    (F : X → Y') (f : Z → Y) (g : X → Z)
    (hF : ∀ x y, edist (F x) (F y) ≤ edist (f (g x)) (f (g y)))
    (hg : ∀ x y, edist (g x) (g y) ≤ edist x y) :
    eHolderNorm β F ≤ eHolderNorm β f := by
  unfold eHolderNorm
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  intro x y
  calc edist (F x) (F y) ≤ edist (f (g x)) (f (g y)) := hF x y
    _ ≤ C * edist (g x) (g y) ^ (β : ℝ) := hC (g x) (g y)
    _ ≤ C * edist x y ^ (β : ℝ) := by gcongr; exact hg x y

end PaperFormalization.Internal

end
