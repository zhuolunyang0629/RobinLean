module

public import PaperFormalization.Internal.Section2EnergyForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic minimization on a linear trace fiber -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Internal
namespace Section2RobinClauses

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem linear_coefficient_zero (b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c) : b = 0 := by
  have hd : 0 < c + 1 := by linarith only [hc]
  have he : 2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c =
      -(b ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
    field_simp [ne_of_gt hd]
    ring
  have hh := h (-b / (c + 1))
  rw [he] at hh
  have hh' : 0 ≤ -(b ^ 2 * (c + 2)) := by
    have hmul := (le_div_iff₀ (sq_pos_of_pos hd)).mp hh
    simpa only [zero_mul] using hmul
  nlinarith only [hh', sq_nonneg b, mul_nonneg (sq_nonneg b) hc]

theorem expansion (B : P →L[ℝ] P →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (u v : P) (t : ℝ) :
    B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [hs v u]
  ring

theorem minimizer_iff (B : P →L[ℝ] P →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x)
    (F : P →L[ℝ] Q) (φ : Q) (u : P) :
    (F u = φ ∧ ∀ v, F v = φ → B u u ≤ B v v) ↔
      (F u = φ ∧ ∀ z, F z = 0 → B u z = 0) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun z hz => linear_coefficient_zero _ _ (hn z) ?_⟩
    intro t
    have ht : F (u + t • z) = φ := by rw [map_add, map_smul, hz, smul_zero, add_zero, hu]
    have hi := hmin (u + t • z) ht
    rw [expansion B hs u z t] at hi
    linarith only [hi]
  · rintro ⟨hu, hz⟩
    refine ⟨hu, ?_⟩
    intro v hv
    have hF : F (v - u) = 0 := by rw [map_sub, hv, hu, sub_self]
    have hb := hz (v - u) hF
    have he := expansion B hs u (v - u) 1
    simp only [one_smul, ← add_sub_assoc, add_sub_cancel_left, one_mul, one_pow] at he
    rw [hb] at he
    linarith only [he, hn (v - u)]

end Section2RobinClauses
end PaperFormalization.Internal

open MeasureTheory
open scoped BigOperators
namespace PaperFormalization.Internal
namespace Section2RobinClauses

variable {n : ℕ}
variable (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))

@[expose] noncomputable def pair
    (v : ↥(Sobolev.h1_subspace
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩))
    (w : ↥(Sobolev.h1_subspace (D 0 ⊔ D 1))) :
    ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) :=
  ⟨WithLp.toLp 2 (v.val, w.val), v.property, w.property⟩

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integral_inner_zero {μ ν : Measure α} (h : ν ≤ μ) (a : α → E) :
    (∫ x, inner ℝ (a x) ((0 : Lp E 2 μ) x) ∂ν) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [((Lp.coeFn_zero E 2 μ).filter_mono (ae_mono h))] with x hx
  simp only [Pi.zero_apply] at hx
  simp only [hx, inner_zero_right, Pi.zero_apply]

theorem integral_mul_sub_zero {μ ν : Measure α} (h : ν ≤ μ) (j a : α → ℝ) :
    (∫ x, j x * (a x - (0 : Lp ℝ 2 μ) x) ∂ν) = ∫ x, j x * a x ∂ν := by
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_zero ℝ 2 μ).filter_mono (ae_mono h)] with x hx
  simp only [Pi.zero_apply] at hx
  rw [hx, sub_zero]

theorem integral_mul_zero_sub {μ ν : Measure α} (h : ν ≤ μ) (j a : α → ℝ) :
    (∫ x, j x * ((0 : Lp ℝ 2 μ) x - a x) ∂ν) = -(∫ x, j x * a x ∂ν) := by
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_zero ℝ 2 μ).filter_mono (ae_mono h)] with x hx
  simp only [Pi.zero_apply] at hx
  simp only [hx, zero_sub, mul_neg]

theorem plus_integrals (μ μV τV : Measure α) (ν τ : Fin 2 → Measure α)
    (hν : ∀ i, ν i ≤ μV) (hτ : ∀ i, τ i ≤ τV)
    (a b c : α → E) (j t : α → ℝ) (q : Lp ℝ 2 τV) (hq : q = 0)
    (γ : ℝ) (k : Fin 2 → ℝ) :
    (∫ x, inner ℝ (a x) (b x) ∂μ) +
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (c x) ((0 : Lp E 2 μV) x) ∂ν i) +
      (∑ i : Fin 2, γ⁻¹ * ∫ x, j x * (t x - q x) ∂τ i) =
    (∫ x, inner ℝ (a x) (b x) ∂μ) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, j x * t x ∂τ i := by
  subst q
  simp_rw [integral_const_mul, integral_inner_zero (hν _), integral_mul_sub_zero (hτ _)]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]

theorem minus_integrals (μ τU : Measure α) (ν τ : Fin 2 → Measure α)
    (hτ : ∀ i, τ i ≤ τU)
    (a b c : α → E) (j t : α → ℝ) (q : Lp ℝ 2 τU) (hq : q = 0)
    (γ : ℝ) (k : Fin 2 → ℝ) :
    (∫ x, inner ℝ (a x) ((0 : Lp E 2 μ) x) ∂μ) +
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (b x) (c x) ∂ν i) +
      (∑ i : Fin 2, γ⁻¹ * ∫ x, j x * (q x - t x) ∂τ i) =
    (∑ i : Fin 2, ∫ x, k i * inner ℝ (b x) (c x) ∂ν i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, j x * t x ∂τ i := by
  subst q
  rw [integral_inner_zero le_rfl]
  simp_rw [integral_mul_zero_sub (hτ _), mul_neg, Finset.sum_neg_distrib]
  ring

end Section2RobinClauses
end PaperFormalization.Internal


namespace PaperFormalization.Internal
namespace Section2RobinClauses

variable {P H K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem split_tests (B : P →L[ℝ] P →L[ℝ] ℝ) (u : P)
    (pair : H → K → P) (left : P → H) (right : P → K)
    [Zero H] [Zero K] (Z : H → Prop) (hzero : Z 0)
    (hl : ∀ v w, left (pair v w) = v)
    (hd : ∀ z, z = pair (left z) 0 + pair 0 (right z))
    (p : H → ℝ) (m : K → ℝ)
    (ht : (∀ v, B u (pair v 0) = p v) ∧ (∀ w, B u (pair 0 w) = m w)) :
    (∀ z, Z (left z) → B u z = 0) ↔
      ((∀ v, Z v → p v = 0) ∧ ∀ w, m w = 0) := by
  constructor
  · intro h
    constructor
    · intro v hv
      exact (ht.1 v).symm.trans (h _ ((hl v 0).symm ▸ hv))
    · intro w
      exact (ht.2 w).symm.trans (h _ ((hl 0 w).symm ▸ hzero))
  · rintro ⟨hp, hm⟩ z hz
    calc
      B u z = B u (pair (left z) 0 + pair 0 (right z)) := congrArg (B u) (hd z)
      _ = B u (pair (left z) 0) + B u (pair 0 (right z)) := map_add (B u) _ _
      _ = p (left z) + m (right z) := congrArg₂ (fun a b : ℝ => a + b) (ht.1 _) (ht.2 _)
      _ = 0 := by rw [hp _ hz, hm, add_zero]

variable {n : ℕ}

theorem pair_decompose
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (z : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
    z = pair Ω D ⟨z.val.fst, z.property.1⟩ 0 + pair Ω D 0 ⟨z.val.snd, z.property.2⟩ := by
  apply Subtype.ext
  change z.val = WithLp.toLp 2 (z.val.fst, 0) + WithLp.toLp 2 (0, z.val.snd)
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact (WithLp.toLp_ofLp 2 z.val).symm

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

theorem fiber_iff (B : P →L[ℝ] P →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x)
    (I : P → ℝ) (hd : ∀ z, B z z = I z)
    (T : P →L[ℝ] Lp ℝ 2 ν) (R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (hR : ∀ f, (R f : α → ℝ) =ᵐ[μ] f) (φ : Lp ℝ 2 μ)
    (A : Set P) (hA : ∀ z, z ∈ A ↔ (T z : α → ℝ) =ᵐ[μ] φ) (u : P) :
    (u ∈ A ∧ ∀ v ∈ A, I u ≤ I v) ↔
      (u ∈ A ∧ ∀ z, (T z : α → ℝ) =ᵐ[μ] 0 → B u z = 0) := by
  let F := R.comp T
  have hF (z : P) (ψ : Lp ℝ 2 μ) : F z = ψ ↔ (T z : α → ℝ) =ᵐ[μ] ψ := by
    constructor
    · intro he
      have hc : (F z : α → ℝ) =ᵐ[μ] ψ := by rw [he]
      exact (hR (T z)).symm.trans hc
    · intro he
      exact Lp.ext ((hR (T z)).trans he)
  have hFm (z : P) : F z = φ ↔ z ∈ A := (hF z φ).trans (hA z).symm
  have hFz (z : P) : F z = 0 ↔ (T z : α → ℝ) =ᵐ[μ] 0 := by
    constructor
    · intro h
      exact ((hF z 0).mp h).trans (Lp.coeFn_zero ℝ 2 μ)
    · intro h
      exact (hF z 0).mpr (h.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  simpa only [hd, hFm, hFz] using minimizer_iff B hs hn F φ u

end Section2RobinClauses
end PaperFormalization.Internal

end
