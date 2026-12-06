module

public import PaperFormalization.Internal.Section7LinearTraceRefl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Section 7, Lemma 7.3: change-of-variables helpers

The reflection `R` preserves the Hausdorff measure on the frontier of an invariant set, and the two weak-form
integrals (gradient pairing and boundary pairing) transform with the factor `s` under `w = s · u ∘ R`. No
integrability is needed: only a.e. congruence, measure preservation and `integral_const_mul`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

/-- `R` is self-adjoint. -/
theorem section7_linear_refl_inner {n : ℕ} (j : Fin n) (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gt836ReflectionIsometry j a) b = inner ℝ a (gt836ReflectionIsometry j b) := by
  conv_lhs => rw [← gt836ReflectionIsometry_involution j b]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- Gradient pairing under `w = s · u ∘ R`, `v' = v ∘ R`. -/
theorem section7_linear_refl_integral_inner {n : ℕ} (j : Fin n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmp : MeasurePreserving (gt836ReflectionIsometry j) μ μ) (s c : ℝ)
    {Gu Gv Gv' Gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hGw : ∀ᵐ x ∂μ, Gw x = s • (gt836ReflectionIsometry j).symm (Gu (gt836ReflectionIsometry j x)))
    (hGv' : ∀ᵐ y ∂μ, Gv' y = (gt836ReflectionIsometry j).symm (Gv (gt836ReflectionIsometry j y))) :
    ∫ x, c * inner ℝ (Gw x) (Gv x) ∂μ = s * ∫ y, c * inner ℝ (Gu y) (Gv' y) ∂μ := by
  set R := gt836ReflectionIsometry j with hR
  have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have h1 : ∫ y, c * inner ℝ (Gu y) (Gv' y) ∂μ = ∫ y, c * inner ℝ (Gu y) (R (Gv (R y))) ∂μ := by
    refine integral_congr_ae (hGv'.mono fun y hy => ?_)
    simp only [hy, hR, gt836ReflectionIsometry_symm]
  have h2 : ∫ y, c * inner ℝ (Gu y) (R (Gv (R y))) ∂μ =
      ∫ x, c * inner ℝ (Gu (R x)) (R (Gv (R (R x)))) ∂μ :=
    (hmp.integral_comp hemb (fun y => c * inner ℝ (Gu y) (R (Gv (R y))))).symm
  have h3 : ∫ x, c * inner ℝ (Gw x) (Gv x) ∂μ =
      ∫ x, s * (c * inner ℝ (Gu (R x)) (R (Gv (R (R x))))) ∂μ := by
    refine integral_congr_ae (hGw.mono fun x hx => ?_)
    simp only [hx, hR, gt836ReflectionIsometry_symm, real_inner_smul_left, section7_linear_refl_inner,
      gt836ReflectionIsometry_involution]
    ring
  rw [h1, h2, h3, integral_const_mul]

/-- Boundary pairing under `Tr w = s · (Tr u) ∘ R`, `Tr v' = (Tr v) ∘ R`. -/
theorem section7_linear_refl_integral_trace {n : ℕ} (j : Fin n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hmp : MeasurePreserving (gt836ReflectionIsometry j) ν ν) (s : ℝ)
    {a tw tv tv' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : ∀ᵐ x ∂ν, tw x = s * a (gt836ReflectionIsometry j x))
    (h2 : ∀ᵐ y ∂ν, tv' y = tv (gt836ReflectionIsometry j y)) :
    ∫ x, tw x * tv x ∂ν = s * ∫ y, a y * tv' y ∂ν := by
  set R := gt836ReflectionIsometry j with hR
  have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have e1 : ∫ y, a y * tv' y ∂ν = ∫ y, a y * tv (R y) ∂ν :=
    integral_congr_ae (h2.mono fun y hy => by simp only [hy])
  have e2 : ∫ y, a y * tv (R y) ∂ν = ∫ x, a (R x) * tv (R (R x)) ∂ν :=
    (hmp.integral_comp hemb (fun y => a y * tv (R y))).symm
  have e3 : ∫ x, tw x * tv x ∂ν = ∫ x, s * (a (R x) * tv (R (R x))) ∂ν := by
    refine integral_congr_ae (h1.mono fun x hx => ?_)
    simp only [hx, hR, gt836ReflectionIsometry_involution]
    ring
  rw [e1, e2, e3, integral_const_mul]

/-- Exterior clause under reflection: the clause for `w` follows from the clause for `u` tested with
`v ∘ R`. -/
theorem section7_linear_refl_clause_ext {n : ℕ} (j : Fin n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (ν : Fin 2 → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : MeasurePreserving (gt836ReflectionIsometry j) μ μ)
    (hν : ∀ i, MeasurePreserving (gt836ReflectionIsometry j) (ν i) (ν i)) (γ s : ℝ)
    (Gu Gw Gv Gv' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (au bu aw bw tv tv' : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : (∫ x, inner ℝ (Gu x) (Gv' x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * tv' x ∂ν i = 0)
    (hGw : ∀ᵐ x ∂μ, Gw x = s • (gt836ReflectionIsometry j).symm (Gu (gt836ReflectionIsometry j x)))
    (hGv' : ∀ᵐ y ∂μ, Gv' y = (gt836ReflectionIsometry j).symm (Gv (gt836ReflectionIsometry j y)))
    (hw : ∀ i, ∀ᵐ x ∂ν i, aw x - bw x =
      s * (au (gt836ReflectionIsometry j x) - bu (gt836ReflectionIsometry j x)))
    (htv' : ∀ i, ∀ᵐ y ∂ν i, tv' y = tv (gt836ReflectionIsometry j y)) :
    (∫ x, inner ℝ (Gw x) (Gv x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * tv x ∂ν i = 0 := by
  have hI := section7_linear_refl_integral_inner j hμ s 1 hGw hGv'
  simp only [one_mul] at hI
  have hB : ∀ i, ∫ x, (aw x - bw x) * tv x ∂ν i = s * ∫ y, (au y - bu y) * tv' y ∂ν i :=
    fun i => section7_linear_refl_integral_trace j (hν i) s (a := fun y => au y - bu y)
      (tw := fun x => aw x - bw x) (hw i) (htv' i)
  simp only [Fin.sum_univ_two] at e ⊢
  rw [hI, hB 0, hB 1]
  linear_combination s * e

/-- Interior clause under reflection. -/
theorem section7_linear_refl_clause_int {n : ℕ} (j : Fin n)
    (μ ν : Fin 2 → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ i, MeasurePreserving (gt836ReflectionIsometry j) (μ i) (μ i))
    (hν : ∀ i, MeasurePreserving (gt836ReflectionIsometry j) (ν i) (ν i)) (γ s : ℝ) (k : Fin 2 → ℝ)
    (Hu Hw Hv Hv' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (au bu aw bw tv tv' : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hu x) (Hv' x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * tv' x ∂ν i = 0)
    (hHw : ∀ i, ∀ᵐ x ∂μ i, Hw x = s • (gt836ReflectionIsometry j).symm (Hu (gt836ReflectionIsometry j x)))
    (hHv' : ∀ i, ∀ᵐ y ∂μ i, Hv' y = (gt836ReflectionIsometry j).symm (Hv (gt836ReflectionIsometry j y)))
    (hw : ∀ i, ∀ᵐ x ∂ν i, aw x - bw x =
      s * (au (gt836ReflectionIsometry j x) - bu (gt836ReflectionIsometry j x)))
    (htv' : ∀ i, ∀ᵐ y ∂ν i, tv' y = tv (gt836ReflectionIsometry j y)) :
    (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hw x) (Hv x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * tv x ∂ν i = 0 := by
  have hI : ∀ i, ∫ x, k i * inner ℝ (Hw x) (Hv x) ∂μ i = s * ∫ y, k i * inner ℝ (Hu y) (Hv' y) ∂μ i :=
    fun i => section7_linear_refl_integral_inner j (hμ i) s (k i) (hHw i) (hHv' i)
  have hB : ∀ i, ∫ x, (aw x - bw x) * tv x ∂ν i = s * ∫ y, (au y - bu y) * tv' y ∂ν i :=
    fun i => section7_linear_refl_integral_trace j (hν i) s (a := fun y => au y - bu y)
      (tw := fun x => aw x - bw x) (hw i) (htv' i)
  simp only [Fin.sum_univ_two] at e ⊢
  rw [hI 0, hI 1, hB 0, hB 1]
  linear_combination s * e

/-- Outer datum under reflection. -/
theorem section7_linear_refl_datum {n : ℕ} (j : Fin n) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : MeasurePreserving (gt836ReflectionIsometry j) ν ν) {s : ℝ} (hss : s * s = 1)
    {tw tu φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x, g (gt836ReflectionIsometry j x) = s * g x)
    (hw : tw =ᵐ[ν] fun x => s * tu (gt836ReflectionIsometry j x)) (hu : tu =ᵐ[ν] φ)
    (hφ : φ =ᵐ[ν] g) : tw =ᵐ[ν] φ := by
  have h2 := hν.quasiMeasurePreserving.ae_eq_comp (hu.trans hφ)
  filter_upwards [hw, h2, hφ] with x a b c
  have b' : tu (gt836ReflectionIsometry j x) = g (gt836ReflectionIsometry j x) := b
  have hgx := hg x
  linear_combination a + s * b' + s * hgx - c + g x * hss

end PaperFormalization.Internal

end
