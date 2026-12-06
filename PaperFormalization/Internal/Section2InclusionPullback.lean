module

public import PaperFormalization.Internal.Section2InclusionPullbackBase
public import PaperFormalization.Frozen.DongLiSmoothTests

/-! # Fixed-shape pullback of an `H¹` Neumann solution (`fixed_shape_pullback_statement`)

Pull an `H¹` function and its surface datum `q` on `D = T '' B`, `T x = R x + a`, back to `B`. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_fixed_shape_pullback : ∀ (n : ℕ) (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n)
  (B D : 𝒪 n), (D : Set (𝔼 n)) = (fun x => R x + a) '' (B : Set (𝔼 n)) →
  ∀ (u : ↥(Sobolev.h1_subspace D)) (q : 𝔼 n → ℝ),
  MemLp q ∞ (RigidSigma D) → (∫ x, q x ∂RigidSigma D) = 0 →
  (∀ ψ : dongli_smooth_tests n,
    (∫ x in (D : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
      ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂RigidSigma D) →
  let qB := fun x => q (R x + a)
  ∃ uB : ↥(Sobolev.h1_subspace B),
    (uB.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (B : Set (𝔼 n))]
      (fun x => u.val.fst (R x + a)) ∧
    (uB.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (B : Set (𝔼 n))]
      (fun x => R.symm (u.val.snd (R x + a))) ∧
    MemLp qB ∞ (RigidSigma B) ∧
    eLpNorm qB ∞ (RigidSigma B) = eLpNorm q ∞ (RigidSigma D) ∧
    (∫ x, qB x ∂RigidSigma B) = 0 ∧
    (∀ ψ : dongli_smooth_tests n,
      (∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (uB.val.snd x)) =
        ∫ x, qB x * (ψ : 𝔼 n → ℝ) x ∂RigidSigma B) := by
  intro n R a B D hD u q hq hq0 hsmooth qB
  obtain ⟨hvol, hsurf⟩ := section2_pullback_measure_preserving R a B D hD
  have hemb := section2_pullback_embedding R a
  obtain ⟨uB, hf, hg⟩ := section2_fixed_shape_pullback_h1 R a B D hD u
  refine ⟨uB, hf, hg, hq.comp_measurePreserving hsurf, ?_, ?_, ?_⟩
  · exact eLpNorm_comp_measurePreserving hq.aestronglyMeasurable hsurf
  · exact (hsurf.integral_comp hemb q).trans hq0
  · intro ψ
    have hψc : ContDiff ℝ ∞ (ψ : 𝔼 n → ℝ) := ψ.property
    let ψ' : dongli_smooth_tests n :=
      ⟨fun y => (ψ : 𝔼 n → ℝ) (R.symm (y - a)),
        hψc.comp (R.symm.contDiff.comp (contDiff_id.sub contDiff_const))⟩
    have hψ := hsmooth ψ'
    have hLHS : (∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (uB.val.snd x)) =
        ∫ x in (D : Set (𝔼 n)), fderiv ℝ (ψ' : 𝔼 n → ℝ) x (u.val.snd x) := by
      calc _ = ∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x
              (R.symm (u.val.snd (R x + a))) := by
            apply integral_congr_ae
            filter_upwards [hg] with x hx
            rw [hx]
        _ = ∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ' : 𝔼 n → ℝ) (R x + a) (u.val.snd (R x + a)) := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact (section2_pullback_fderiv R a _ hψc x _).symm
        _ = _ := hvol.integral_comp hemb (fun y => fderiv ℝ (ψ' : 𝔼 n → ℝ) y (u.val.snd y))
    have hRHS : (∫ x, qB x * (ψ : 𝔼 n → ℝ) x ∂RigidSigma B) =
        ∫ x, q x * (ψ' : 𝔼 n → ℝ) x ∂RigidSigma D := by
      calc _ = ∫ x, q (R x + a) * (ψ' : 𝔼 n → ℝ) (R x + a) ∂RigidSigma B := by
            apply integral_congr_ae
            filter_upwards [] with x
            have hx : (ψ' : 𝔼 n → ℝ) (R x + a) = (ψ : 𝔼 n → ℝ) x := by simp [ψ']
            change q (R x + a) * (ψ : 𝔼 n → ℝ) x = _
            rw [hx]
        _ = _ := hsurf.integral_comp hemb (fun y => q y * (ψ' : 𝔼 n → ℝ) y)
    rw [hLHS, hRHS]
    exact hψ

end PaperFormalization.Internal

end
