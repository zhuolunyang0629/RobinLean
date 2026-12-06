module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Mollify

/-! # The inhomogeneous Section 5 operator in GT 8.22 form

On `B = ball 0 R` the reduced equation `div((ε+|t|²)∇u) - (2/γ) u = div F + G` is GT's
divergence-form equation with `A(x) = (ε + ‖x‖²) I`, `b = c = 0`, `z = -2/γ`, `f = F`,
`g = G` (`G` is not negated). This file records the measurability, ellipticity (`λ = ε`),
Frobenius (`Λ = d (ε + R²)`) and lower-order (`ν = ε⁻¹ (2 γ⁻¹) + 1`) bounds, the local
integrability of the GT fluxes, and the GT 8.22 weak identity for C¹ tests. Sign check: the
frozen identity is `∫ Dψ((ε+‖t‖²)∇u - F) + ∫ (2γ⁻¹ u + G) ψ = 0`; GT's
`∫ Dψ(A∇u + bu - F) - ∫ (c·∇u + zu - G) ψ` has the same integrands since
`c·∇u + zu - G = -(2γ⁻¹ u + G)`. C^∞ tests extend to C¹ tests by
`section5_a01_gt811_weak_c1_of_smooth` once `F`, `G` are integrable on the ball. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace PaperFormalization.Internal

/-- The principal coefficient field `x ↦ (ε + ‖x‖²) I` of the reduced operator. -/
@[expose] noncomputable def section5_a03_gt822_coeff {d : ℕ} (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ε + ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

/-- Action of the coefficient field. -/
theorem section5_a03_gt822_coeff_apply {d : ℕ} (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    section5_a03_gt822_coeff ε x ξ = (ε + ‖x‖ ^ 2) • ξ := rfl

/-- Matrix entries `a^{ij}(x) = (ε + ‖x‖²) δ_{ij}` in the standard basis. -/
theorem section5_a03_gt822_coeff_entry {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    (section5_a03_gt822_coeff ε x (PiLp.single 2 j (1 : ℝ))) i =
      if i = j then ε + ‖x‖ ^ 2 else 0 := by
  rw [section5_a03_gt822_coeff_apply, PiLp.smul_apply, PiLp.single_apply]
  split_ifs <;> simp

/-- The matrix entries are measurable (indeed continuous). -/
theorem section5_a03_gt822_coeff_aestronglyMeasurable {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    AEStronglyMeasurable (fun x => (section5_a03_gt822_coeff ε x (PiLp.single 2 j (1 : ℝ))) i)
      μ := by
  simp only [section5_a03_gt822_coeff_entry]
  split_ifs
  · exact (continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable
  · exact aestronglyMeasurable_const

/-- Strict ellipticity with `λ = ε`. -/
theorem section5_a03_gt822_coeff_elliptic {d : ℕ} {ε : ℝ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    ε * ‖ξ‖ ^ 2 ≤ inner ℝ ξ (section5_a03_gt822_coeff ε x ξ) := by
  rw [section5_a03_gt822_coeff_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖ξ‖)]

/-- Frobenius bound with `Λ = d (ε + R²)` on the ball. -/
theorem section5_a03_gt822_coeff_frobenius {d : ℕ} (hd : 1 ≤ d) {ε R : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    (Finset.univ.sum fun i : Fin d => Finset.univ.sum fun j : Fin d =>
      ((section5_a03_gt822_coeff ε x (PiLp.single 2 j (1 : ℝ))) i) ^ 2) ≤
      ((d : ℝ) * (ε + R ^ 2)) ^ 2 := by
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hinner (i : Fin d) : (Finset.univ.sum fun j : Fin d =>
      ((section5_a03_gt822_coeff ε x (PiLp.single 2 j (1 : ℝ))) i) ^ 2) = (ε + ‖x‖ ^ 2) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [section5_a03_gt822_coeff_entry]
    · intro j _ hj
      simp [section5_a03_gt822_coeff_entry, Ne.symm hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ ε + ‖x‖ ^ 2 := by positivity
  have h1 : (ε + ‖x‖ ^ 2) ^ 2 ≤ (ε + R ^ 2) ^ 2 :=
    pow_le_pow_left₀ h0 (by nlinarith [norm_nonneg x]) 2
  have h2 : 0 ≤ (ε + R ^ 2) ^ 2 := sq_nonneg _
  calc (d : ℝ) * (ε + ‖x‖ ^ 2) ^ 2 ≤ d * (ε + R ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ (d * d) * (ε + R ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) h2
    _ = ((d : ℝ) * (ε + R ^ 2)) ^ 2 := by ring

/-- Lower-order bound with `b = c = 0`, `z = -2/γ`, `λ = ε`, `ν = ε⁻¹ (2 γ⁻¹) + 1`. -/
theorem section5_a03_gt822_lower_order_bound {d : ℕ} {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ε⁻¹ ^ 2 * (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) +
      ε⁻¹ * |-(2 * γ⁻¹)| ≤ (ε⁻¹ * (2 * γ⁻¹) + 1) ^ 2 := by
  have hX : 0 ≤ ε⁻¹ * (2 * γ⁻¹) := by positivity
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * γ⁻¹)]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, zero_add]
  nlinarith [hX]

/-- Local integrability of the GT flux `A ∇u + u b`. -/
theorem section5_a03_gt822_locallyIntegrableOn_flux {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn (fun x => section5_a03_gt822_coeff ε x (u.val.snd x) +
      u.val.fst x • (0 : EuclideanSpace ℝ (Fin d))) (Metric.ball 0 R) volume := by
  have hsnd := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.snd)
  refine IntegrableOn.locallyIntegrableOn (s := Metric.ball 0 R) ?_
  exact (section5_a01_gt811_integrable_weight_smul hε hsnd).congr
    (ae_of_all _ fun x => by simp [section5_a03_gt822_coeff_apply])

/-- Local integrability of the GT lower-order term `c · ∇u + z u`. -/
theorem section5_a03_gt822_locallyIntegrableOn_lower {d : ℕ} {R : ℝ} (γ : ℝ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn (fun x => inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (u.val.snd x) +
      -(2 * γ⁻¹) * u.val.fst x) (Metric.ball 0 R) volume := by
  have hfst := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.fst)
  refine IntegrableOn.locallyIntegrableOn (s := Metric.ball 0 R) ?_
  exact (hfst.const_mul (-(2 * γ⁻¹))).congr (ae_of_all _ fun x => by simp)

/-- The GT 8.22 weak identity (`b = c = 0`, `z = -2/γ`, data `F`, `G`) for C¹ tests. -/
theorem section5_a03_gt822_weak_identity {d : ℕ} {R ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Section5.section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ε 1 γ hε
      zero_lt_one hγ u F G)
    (hF : Integrable F (volume.restrict (Metric.ball 0 R)))
    (hG : Integrable G (volume.restrict (Metric.ball 0 R)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 R) :
    Integrable (fun x => fderiv ℝ ψ x (section5_a03_gt822_coeff ε x (u.val.snd x) +
        u.val.fst x • (0 : EuclideanSpace ℝ (Fin d)) - F x))
      (volume.restrict (Metric.ball 0 R)) ∧
    Integrable (fun x => (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (u.val.snd x) +
        -(2 * γ⁻¹) * u.val.fst x - G x) * ψ x)
      (volume.restrict (Metric.ball 0 R)) ∧
    (∫ x, fderiv ℝ ψ x (section5_a03_gt822_coeff ε x (u.val.snd x) +
        u.val.fst x • (0 : EuclideanSpace ℝ (Fin d)) - F x)
      ∂volume.restrict (Metric.ball 0 R)) -
    (∫ x, (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (u.val.snd x) +
        -(2 * γ⁻¹) * u.val.fst x - G x) * ψ x
      ∂volume.restrict (Metric.ball 0 R)) = 0 := by
  have hsnd := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.snd)
  have hfst := section5_a01_gt811_integrable_of_memLp_ball (R := R) (Lp.memLp u.val.fst)
  have hW := (section5_a01_gt811_integrable_weight_smul hε hsnd).sub hF
  have hh := (hfst.const_mul (2 * γ⁻¹)).add hG
  have hid : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 R →
      (∫ t, (fderiv ℝ φ t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t - F t)
        ∂volume.restrict (Metric.ball 0 R)) +
        ∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * φ t ∂volume.restrict (Metric.ball 0 R) = 0 := by
    intro φ hφ hφc hφs
    exact (hu.2.2 φ hφ hφc hφs).2.2.2.2
  have hC1 := section5_a01_gt811_weak_c1_of_smooth Metric.isOpen_ball hW hh hid hψ hc hs
  have hA := section5_a01_gt811_integrable_fderiv_apply hψ hc hW
  have hB := section5_a01_gt811_integrable_mul_test hψ.continuous hc hh
  have e1 : ∀ x, section5_a03_gt822_coeff ε x (u.val.snd x) +
      u.val.fst x • (0 : EuclideanSpace ℝ (Fin d)) - F x =
      (ε + 1 * ‖x‖ ^ 2) • u.val.snd x - F x := fun x => by
    simp [section5_a03_gt822_coeff_apply]
  have e2 : ∀ x, (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (u.val.snd x) +
      -(2 * γ⁻¹) * u.val.fst x - G x) * ψ x = -((2 * γ⁻¹ * u.val.fst x + G x) * ψ x) :=
    fun x => by simp only [inner_zero_left]; ring
  simp only [e1, e2]
  refine ⟨hA, hB.neg, ?_⟩
  rw [integral_neg, sub_neg_eq_add]
  exact hC1


end PaperFormalization.Internal

end
