module

public import PaperFormalization.Internal.GT836NormalLiftBoundary
public import PaperFormalization.Internal.GT836NormalLiftGeometry

/-! # Ambient normal lift and its exact coordinate jet -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal
/-- The concrete ambient lift for globally Hölder data, regularized tangentially. -/
@[expose] noncomputable def gt836_globalNormalLift {n : ℕ}
    (j : Fin n) (ρ h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gt836_normalJet ρ h ((gt836_normalProjection n j) x, x j)

/-- The constructed lift is zero on the interface. -/
theorem gt836_globalNormalLift_zero {n : ℕ} (j : Fin n)
    (ρ h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x j = 0) : gt836_globalNormalLift j ρ h x = 0 := by
  simp only [gt836_globalNormalLift, hx, gt836_normalJet_zero]

/-- Exact ambient boundary differential of the variable-scale construction. -/
theorem gt836_globalNormalLift_hasFDerivAt
    {n : ℕ} (j : Fin n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : HolderWith K β h) (x : EuclideanSpace ℝ (Fin n)) (hx : x j = 0) :
    HasFDerivAt (gt836_globalNormalLift j ρ h)
      ((h x) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) x := by
  let Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (gt836_normalProjection n j).prod (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j)
  have hQx : Q x = (x, 0) := by
    simp only [Q, ContinuousLinearMap.prod_apply, gt836_normalProjection,
      sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, hx, zero_smul, sub_zero]
  have hw : HasFDerivAt (gt836_normalJet ρ h)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (h x))
      (Q x) := by
    rw [hQx]
    exact gt836_normalJet_hasFDerivAt hρ hc hn hs hm hβ hh x
  have hcomp := hw.comp x Q.hasFDerivAt
  change HasFDerivAt ((gt836_normalJet ρ h) ∘ Q) _ x
  have heq : (h x) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j =
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (h x)).comp Q := by
    ext v
    change h x * v j = v j * h x
    exact mul_comm _ _
  rw [heq]
  exact hcomp

/-- The literal coordinate normal-lift identity from Appendix B, for global data. -/
theorem gt836_globalNormalLift_exact_jet
    {n : ℕ} (j : Fin n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : HolderWith K β h) (x : EuclideanSpace ℝ (Fin n)) (hx : x j = 0) :
    gt836_globalNormalLift j ρ h x = 0 ∧
      ∀ i : Fin n,
        (fderiv ℝ (gt836_globalNormalLift j ρ h) x) (PiLp.single 2 i (1 : ℝ)) =
          if i = j then h x else 0 := by
  refine ⟨gt836_globalNormalLift_zero j ρ h x hx, ?_⟩
  intro i
  rw [(gt836_globalNormalLift_hasFDerivAt j hρ hc hn hs hm hβ hh x hx).fderiv]
  by_cases hi : i = j
  · subst i
    simp
  · have hji : j ≠ i := Ne.symm hi
    simp [hi, hji]

end PaperFormalization.Internal

end
