module

public import PaperFormalization.Internal.Section7MainProjStatements2
public import PaperFormalization.Internal.Section7MainProjComposeAux
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section5SphereIsometry
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: sphere moments

Coordinate reflections and transpositions are isometries preserving `P = section5SphereProbability (n−1) _ 1`
(`section5_sphere_isometry`); hence `∫ ξ₁ = 0`, `∫ ξᵢ ξ₁ = 0` (`i ≠ 1`), `∫ ξᵢ² = c²` for all `i`, and
`(n−1) c² = ∫ |ξ|² = 1`. For `n = 2` this is the two-point measure with `c² = 1`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Isometries of `ℝ^{n−1}` preserve the integrals against `P`. -/
theorem section7_proj_sphere_iso_integral (n : ℕ) (hn : 2 ≤ n)
    (Q : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    ∫ ξ, f (Q ξ) ∂(t7pP n hn) = ∫ ξ, f ξ ∂(t7pP n hn) := by
  have hmp : MeasurePreserving Q (t7pP n hn) (t7pP n hn) :=
    ⟨Q.continuous.measurable, section5_sphere_isometry (n - 1) (by omega) 1 zero_lt_one Q⟩
  exact hmp.integral_comp Q.toHomeomorph.measurableEmbedding f

/-- The reflection `ξᵢ ↦ −ξᵢ`. -/
noncomputable def section7_proj_refl {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem section7_proj_refl_apply {d : ℕ} (i k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    section7_proj_refl i x k = if k = i then -x k else x k := by
  unfold section7_proj_refl
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : k = i
  · simp [h]
  · simp [h]

/-- The transposition of coordinates `i ↔ j`. -/
noncomputable def section7_proj_swap {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem section7_proj_swap_apply {d : ℕ} (i j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    section7_proj_swap i j x k = x (Equiv.swap i j k) := by
  unfold section7_proj_swap
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft'_apply, Equiv.symm_swap]

theorem section7_proj_moments : t7_proj_moments_statement := by
  intro n hn
  have := section7_proj_isProb n hn
  have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
  set j := t7j1 n hn
  -- integrability of the quadratic monomials
  have hint : ∀ i k : Fin (n - 1),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin (n - 1)) => ξ i * ξ k) (t7pP n hn) := by
    intro i k
    refine section7_proj_sphere_integrable _ hnorm _
      (((section7_proj_coord_contDiff i).continuous.mul
        (section7_proj_coord_contDiff k).continuous).measurable) 1 ?_
    intro θ hθ
    have h1 := section7_proj_coord_abs_le i θ
    have h2 := section7_proj_coord_abs_le k θ
    rw [hθ] at h1 h2
    rw [abs_mul]
    nlinarith [abs_nonneg (θ i), abs_nonneg (θ k)]
  -- odd moments vanish
  have hodd : ∀ i k : Fin (n - 1), i ≠ k →
      ∫ ξ, ξ i * ξ k ∂(t7pP n hn) = 0 := by
    intro i k hik
    have h := section7_proj_sphere_iso_integral n hn (section7_proj_refl i)
      (fun ξ => ξ i * ξ k)
    simp only [section7_proj_refl_apply, if_neg (Ne.symm hik), ↓reduceIte] at h
    have h2 : ∫ ξ, -ξ i * ξ k ∂(t7pP n hn) = -∫ ξ, ξ i * ξ k ∂(t7pP n hn) := by
      rw [← integral_neg]
      congr 1
      funext ξ
      ring
    rw [h2] at h
    linarith
  have hmean : ∫ ξ, ξ j ∂(t7pP n hn) = 0 := by
    have h := section7_proj_sphere_iso_integral n hn (LinearIsometryEquiv.neg ℝ)
      (fun ξ => ξ j)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, integral_neg] at h
    linarith
  -- all squares have the same mean
  have hsq : ∀ i : Fin (n - 1), ∫ ξ, ξ i * ξ i ∂(t7pP n hn) = ∫ ξ, ξ j ^ 2 ∂(t7pP n hn) := by
    intro i
    have h := section7_proj_sphere_iso_integral n hn (section7_proj_swap i j)
      (fun ξ => ξ j ^ 2)
    simp only [section7_proj_swap_apply, Equiv.swap_apply_right] at h
    rw [← h]
    congr 1
    funext ξ
    ring
  -- the sum of the squares is one
  have hsum : ∑ i : Fin (n - 1), ∫ ξ, ξ i * ξ i ∂(t7pP n hn) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hint i i)]
    have h1 : (fun ξ : EuclideanSpace ℝ (Fin (n - 1)) => ∑ i, ξ i * ξ i) =ᵐ[t7pP n hn]
        fun _ => (1 : ℝ) := by
      filter_upwards [hnorm] with ξ hξ
      have e : ∑ i, ξ i * ξ i = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [e, hξ, one_pow]
    rw [integral_congr_ae h1]
    simp
  have hcard : ((n - 1 : ℕ) : ℝ) * ∫ ξ, ξ j ^ 2 ∂(t7pP n hn) = 1 := by
    rw [← hsum]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hpos : 0 < ∫ ξ, ξ j ^ 2 ∂(t7pP n hn) := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  refine ⟨hpos, by nlinarith, hmean, ?_⟩
  intro v
  have hexp : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      inner ℝ v ξ * ξ j = ∑ i, v i * (ξ i * ξ j) := by
    intro ξ
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => (hint i j).const_mul (v i))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single j]
  · rw [show (∫ ξ, ξ j * ξ j ∂(t7pP n hn)) = ∫ ξ, ξ j ^ 2 ∂(t7pP n hn) from hsq j]
  · intro i _ hij
    rw [hodd i j hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

end PaperFormalization.Internal

end
