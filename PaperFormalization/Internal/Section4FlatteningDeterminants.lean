module

public import PaperFormalization.Internal.Section4FlatteningDerivativeInverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

theorem section4_det_lower_block {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (u : E →ₗ[ℝ] ℝ) (c : ℝ) :
    let fst : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ
    let snd : E × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ
    let f : E × ℝ →ₗ[ℝ] E × ℝ := fst.prod (u.comp fst + c • snd)
    LinearMap.det f = c := by
  let fst : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ
  let snd : E × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ
  let f : E × ℝ →ₗ[ℝ] E × ℝ := fst.prod (u.comp fst + c • snd)
  let U : Submodule ℝ (E × ℝ) := LinearMap.ker fst
  have hU : U ≤ U.comap f := by
    intro x hx
    change fst (f x) = 0
    have hx' : fst x = 0 := by change fst x = 0 at hx; exact hx
    have hfx : fst (f x) = fst x := by change fst x = fst x; rfl
    rw [hfx]
    exact hx'
  let eU : U ≃ₗ[ℝ] ℝ :=
    { toFun := fun x => x.1.2
      invFun := fun r => ⟨(0, r), by change fst (0, r) = 0; rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · have hx : x.1.1 = 0 := x.2
          simpa using hx.symm
        · rfl
      right_inv := by intro r; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro q x; rfl }
  have hconj : (eU.toLinearMap.comp (f.restrict hU)).comp eU.symm.toLinearMap =
      c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext
    intro r
    simp [eU, f, fst, snd, U, LinearMap.comp_apply]
  have hdetU : LinearMap.det (f.restrict hU) = c := by
    calc
      LinearMap.det (f.restrict hU) =
          LinearMap.det ((eU.toLinearMap.comp (f.restrict hU)).comp eU.symm.toLinearMap) :=
        (LinearMap.det_conj (f.restrict hU) eU).symm
      _ = c := by rw [hconj]; simp [LinearMap.det_smul]
  have hfstSurj : Function.Surjective fst := by
    intro z
    exact ⟨(z, 0), rfl⟩
  let eQ := fst.quotKerEquivOfSurjective hfstSurj
  let qMap := U.mapQ U f hU
  have hqcomp : eQ.toLinearMap.comp qMap = eQ.toLinearMap := by
    apply Submodule.quot_hom_ext
    intro x
    change eQ (Submodule.Quotient.mk (f x)) =
      eQ (Submodule.Quotient.mk x)
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    change fst x = fst x
    rfl
  have hqconj : (eQ.toLinearMap.comp qMap).comp eQ.symm.toLinearMap =
      (LinearMap.id : E →ₗ[ℝ] E) := by
    calc
      (eQ.toLinearMap.comp qMap).comp eQ.symm.toLinearMap =
          eQ.toLinearMap.comp eQ.symm.toLinearMap := by rw [hqcomp]
      _ = LinearMap.id := by simp
  have hdetQ : LinearMap.det qMap = 1 := by
    calc
      LinearMap.det qMap =
          LinearMap.det ((eQ.toLinearMap.comp qMap).comp eQ.symm.toLinearMap) :=
        (LinearMap.det_conj qMap eQ).symm
      _ = 1 := by rw [hqconj]; simp
  calc
    LinearMap.det f = LinearMap.det (f.restrict hU) * LinearMap.det qMap :=
      LinearMap.det_eq_det_mul_det U f hU
    _ = c := by rw [hdetU, hdetQ]; ring
theorem section4FlatteningMap_det {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C2 : ContDiffOn ℝ 2 h₀ (Metric.ball 0 R))
    (h₁C2 : ContDiffOn ℝ 2 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {y : Section4FlatteningE n} (hy : y ∈ section4FlatteningY Q ε R) :
    LinearMap.det (fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y).toLinearMap =
      section4FlatteningDelta ε h₀ h₁ (Q y).fst / (2 * ε) := by
  have hderiv := section4FlatteningMap_fderiv hε hc₁ h₀ h₁ h₀C2 h₁C2
    hgeom a Q hy
  rw [hderiv]
  let t := (Q y).fst
  let d := section4FlatteningDelta ε h₀ h₁ t
  let r := ((Q y).snd + ε) / (2 * ε)
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let e : Section4FlatteningE n ≃ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    Q.toLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv
  let D₀ := (fderiv ℝ h₀ t).toLinearMap
  let D₁ := (fderiv ℝ h₁ t).toLinearMap
  let u : Section4FlatteningE (n - 1) →ₗ[ℝ] ℝ := D₁ + r • (D₀ - D₁)
  let cRatio := d / (2 * ε)
  let fst : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) :=
    LinearMap.fst ℝ _ _
  let snd : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let g : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    fst.prod (u.comp fst + cRatio • snd)
  have hconj : (e.toLinearMap.comp
      (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap).comp
        e.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro z
    change e (section4FlatteningMapDerivative ε h₀ h₁ Q y (e.symm z)) = g z
    apply Prod.ext
    · simp [e, g, fst, snd, section4FlatteningMapDerivative, pL, qL, lp]
    · simp [e, g, fst, snd, section4FlatteningMapDerivative, pL, qL, lp,
        t, d, r, D₀, D₁, u, cRatio]
      simp [div_eq_mul_inv]
      ring
  calc
    LinearMap.det (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap =
        LinearMap.det ((e.toLinearMap.comp
          (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap).comp
            e.symm.toLinearMap) :=
          (LinearMap.det_conj _ e).symm
    _ = LinearMap.det g := by rw [hconj]
    _ = d / (2 * ε) := by
      simpa [g, cRatio] using section4_det_lower_block u cRatio
    _ = section4FlatteningDelta ε h₀ h₁ (Q y).fst / (2 * ε) := by rfl


end PaperFormalization.Internal
