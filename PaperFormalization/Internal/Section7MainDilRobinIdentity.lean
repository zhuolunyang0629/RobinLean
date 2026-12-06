module

public import PaperFormalization.Internal.Section7MainDilRobinMeasure
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

/-! # DIL-A2, the Robin weak form under the dilation `x ↦ μ x`

Bulk integrals scale by `μⁿ` and surface (`𝓗^{n-1}`) integrals by `μ^{n-1}`; with `∇u′(μx) = ∇u(x)`,
`∇v′(μx) = μ⁻¹ ∇v(x)`, traces `u′ = μ u`, `v′ = v` at corresponding points and `γ′ = μγ`, both test
clauses of the frozen weak form are multiplied by `μ^{n-1}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace PaperFormalization.Internal

/-- Volume integrals over `W' = μ W` with `F(μ x) = c F₀(x)`. -/
theorem section7_dilrobin_volume_scale {n : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (W W' : Set (EuclideanSpace ℝ (Fin n))) (hW' : W' = (fun x => μ • x) '' W)
    (F F₀ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (h : ∀ᵐ x ∂volume.restrict W, F (μ • x) = c * F₀ x) :
    ∫ y, F y ∂volume.restrict W' = μ ^ n * c * ∫ x, F₀ x ∂volume.restrict W := by
  rw [section7_dilrobin_volume_integral n μ hμ W' F, section7_dilrobin_preimage μ hμ W W' hW',
    integral_congr_ae h, integral_const_mul, mul_assoc]

/-- `𝓗^{m}` integrals over `S'` with `(μ •)⁻¹' S' = S` and `F(μ x) = c F₀(x)`. -/
theorem section7_dilrobin_surface_scale {n : ℕ} (m : ℕ) (μ : ℝ) (hμ : 0 < μ)
    (S S' : Set (EuclideanSpace ℝ (Fin n)))
    (hS : (fun x : EuclideanSpace ℝ (Fin n) => μ • x) ⁻¹' S' = S)
    (F F₀ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (h : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin n))).restrict S,
      F (μ • x) = c * F₀ x) :
    ∫ y, F y ∂(Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin n))).restrict S' =
      μ ^ m * c * ∫ x, F₀ x ∂(Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin n))).restrict S := by
  rw [section7_dilrobin_hausdorff_integral n m μ hμ S' F, hS, integral_congr_ae h,
    integral_const_mul, mul_assoc]

/-- `(μγ)⁻¹ (μ^{n-1} μ s) = μ^{n-1} (γ⁻¹ s)`. -/
theorem section7_dilrobin_coeff (μ γ s : ℝ) (hμ : 0 < μ) (m : ℕ) :
    (μ * γ)⁻¹ * (μ ^ m * μ * s) = μ ^ m * (γ⁻¹ * s) := by
  rw [mul_inv]
  calc μ⁻¹ * γ⁻¹ * (μ ^ m * μ * s) = μ ^ m * (μ * μ⁻¹) * (γ⁻¹ * s) := by ring
    _ = μ ^ m * (γ⁻¹ * s) := by rw [mul_inv_cancel₀ hμ.ne', mul_one]

/-- `μⁿ μ⁻¹ = μ^{n-1}` for `n ≥ 1`. -/
theorem section7_dilrobin_pow (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : 1 ≤ n) :
    μ ^ n * μ⁻¹ = μ ^ (n - 1) := by
  rw [← pow_sub_one_mul (by omega : n ≠ 0) μ, mul_assoc, mul_inv_cancel₀ hμ.ne', mul_one]

/-- The exterior test clause under the dilation. -/
theorem section7_dilrobin_outer_clause {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (hμ : 0 < μ) (γ : ℝ)
    (U U' : Set (EuclideanSpace ℝ (Fin n))) (hU' : U' = (fun x => μ • x) '' U)
    (S S' : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ i, (fun x : EuclideanSpace ℝ (Fin n) => μ • x) ⁻¹' S' i = S i)
    (gu gu' gv gv' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a a' b b' c c' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hgu : ∀ᵐ x ∂volume.restrict U, gu' (μ • x) = gu x)
    (hgv : ∀ᵐ x ∂volume.restrict U, gv' (μ • x) = μ⁻¹ • gv x)
    (ha : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), a' (μ • x) = μ * a x)
    (hb : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), b' (μ • x) = μ * b x)
    (hc : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), c' (μ • x) = c x)
    (h0 : (∫ x, inner ℝ (gu x) (gv x) ∂volume.restrict U) +
      (∑ i : Fin 2, γ⁻¹ * ∫ x, (a x - b x) * c x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S i)) = 0) :
    (∫ y, inner ℝ (gu' y) (gv' y) ∂volume.restrict U') +
      (∑ i : Fin 2, (μ * γ)⁻¹ * ∫ y, (a' y - b' y) * c' y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S' i)) = 0 := by
  have e1 := section7_dilrobin_volume_scale μ hμ U U' hU' (fun y => inner ℝ (gu' y) (gv' y))
    (fun x => inner ℝ (gu x) (gv x)) μ⁻¹ (by
      filter_upwards [hgu, hgv] with x h1 h2
      rw [h1, h2, inner_smul_right])
  have e2 : ∀ i, ∫ y, (a' y - b' y) * c' y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S' i) =
      μ ^ (n - 1) * μ * ∫ x, (a x - b x) * c x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S i) := fun i =>
    section7_dilrobin_surface_scale (n - 1) μ hμ (S i) (S' i) (hS i) _ _ μ (by
      filter_upwards [ha i, hb i, hc i] with x h1 h2 h3
      rw [h1, h2, h3]
      ring)
  rw [Fin.sum_univ_two] at h0
  rw [e1, Fin.sum_univ_two, e2 0, e2 1, section7_dilrobin_coeff μ γ _ hμ,
    section7_dilrobin_coeff μ γ _ hμ, section7_dilrobin_pow μ hμ n hn]
  linear_combination μ ^ (n - 1) * h0

/-- The inclusion test clause under the dilation. -/
theorem section7_dilrobin_incl_clause {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (hμ : 0 < μ) (γ : ℝ)
    (k : Fin 2 → ℝ) (D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hD' : ∀ i, D' i = (fun x => μ • x) '' D i)
    (S S' : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ i, (fun x : EuclideanSpace ℝ (Fin n) => μ • x) ⁻¹' S' i = S i)
    (gu gu' gw gw' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a a' b b' c c' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hgu : ∀ i, ∀ᵐ x ∂volume.restrict (D i), gu' (μ • x) = gu x)
    (hgw : ∀ i, ∀ᵐ x ∂volume.restrict (D i), gw' (μ • x) = μ⁻¹ • gw x)
    (ha : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), a' (μ • x) = μ * a x)
    (hb : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), b' (μ • x) = μ * b x)
    (hc : ∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S i), c' (μ • x) = c x)
    (h0 : (∑ i : Fin 2, ∫ x, k i * inner ℝ (gu x) (gw x) ∂volume.restrict (D i)) -
      (∑ i : Fin 2, γ⁻¹ * ∫ x, (a x - b x) * c x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S i)) = 0) :
    (∑ i : Fin 2, ∫ y, k i * inner ℝ (gu' y) (gw' y) ∂volume.restrict (D' i)) -
      (∑ i : Fin 2, (μ * γ)⁻¹ * ∫ y, (a' y - b' y) * c' y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S' i)) = 0 := by
  have e1 : ∀ i, ∫ y, k i * inner ℝ (gu' y) (gw' y) ∂volume.restrict (D' i) =
      μ ^ n * μ⁻¹ * ∫ x, k i * inner ℝ (gu x) (gw x) ∂volume.restrict (D i) := fun i =>
    section7_dilrobin_volume_scale μ hμ (D i) (D' i) (hD' i) _ _ μ⁻¹ (by
      filter_upwards [hgu i, hgw i] with x h1 h2
      rw [h1, h2, inner_smul_right]
      ring)
  have e2 : ∀ i, ∫ y, (a' y - b' y) * c' y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S' i) =
      μ ^ (n - 1) * μ * ∫ x, (a x - b x) * c x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (S i) := fun i =>
    section7_dilrobin_surface_scale (n - 1) μ hμ (S i) (S' i) (hS i) _ _ μ (by
      filter_upwards [ha i, hb i, hc i] with x h1 h2 h3
      rw [h1, h2, h3]
      ring)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h0
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e1 0, e1 1, e2 0, e2 1, section7_dilrobin_coeff μ γ _ hμ,
    section7_dilrobin_coeff μ γ _ hμ, section7_dilrobin_pow μ hμ n hn]
  linear_combination μ ^ (n - 1) * h0

end PaperFormalization.Internal

end
