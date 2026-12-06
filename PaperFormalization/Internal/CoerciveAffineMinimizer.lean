module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Abstract coercive forms on Hilbert spaces

Existence, stationarity, and minimization for coercive bilinear forms, including
forms restricted to a closed affine subspace.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open ContinuousLinearMap InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem exists_unique_bilin_eq_of_isCoercive (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hB : IsCoercive B) (ℓ : X →L[ℝ] ℝ) :
    ∃! z : X, ∀ w : X, B z w = ℓ w := by
  let A := hB.continuousLinearEquivOfBilin
  let r := (InnerProductSpace.toDual ℝ X).symm ℓ
  let z := A.symm r
  refine ⟨z, ?_, ?_⟩
  · intro w
    calc
      B z w = ⟪A z, w⟫_ℝ := (hB.continuousLinearEquivOfBilin_apply z w).symm
      _ = ⟪r, w⟫_ℝ := by simp [z]
      _ = ℓ w := by simp [r]
  · intro y hy
    apply A.injective
    have hr : r = A y := hB.unique_continuousLinearEquivOfBilin (v := y) (f := r) (by
      intro w
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hy w).symm)
    calc
      A y = r := hr.symm
      _ = A z := by simp [z]

theorem exists_unique_stationary_affine_of_coercive_on
    (Z : ClosedSubmodule ℝ X) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hB : ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖z‖ ^ 2 ≤ B z z) (l : X) :
    ∃! u : X, (u - l) ∈ Z ∧ ∀ z : Z, B u z = 0 := by
  let i : Z →L[ℝ] X := Z.toSubmodule.subtypeL
  have i_apply (z : Z) : i z = (z : X) := by
    simpa only [i] using Z.toSubmodule.subtypeL_apply z
  let BZ : Z →L[ℝ] Z →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ Z X ℝ).flip i).comp (B.comp i)
  let LZ : Z →L[ℝ] ℝ := (- B l).comp i
  have hBZ : IsCoercive BZ := by
    rcases hB with ⟨c, hc, hcz⟩
    refine ⟨c, hc, ?_⟩
    intro z
    calc
      c * ‖z‖ * ‖z‖ = c * ‖z‖ ^ 2 := by rw [pow_two]; ring
      _ ≤ B z z := hcz z
      _ = BZ z z := by simp [BZ, i_apply]
  rcases exists_unique_bilin_eq_of_isCoercive BZ hBZ LZ with ⟨z, hz, hzu⟩
  let u : X := l + i z
  refine ⟨u, ?_, ?_⟩
  · constructor
    · change (l + i z - l) ∈ Z
      rw [i_apply z]
      have heq : l + (z : X) - l = (z : X) := by abel
      rw [heq]
      exact z.property
    · intro w
      have hz' : B (i z) (i w) = -(B l (i w)) := by
        simpa [BZ, LZ] using hz w
      change B (l + i z) (i w) = 0
      simp only [map_add, add_apply]
      rw [hz']
      ring
  · intro v hv
    let q : Z := ⟨v - l, hv.1⟩
    have hqsol : ∀ w : Z, BZ q w = LZ w := by
      intro w
      calc
        BZ q w = B (i q) (i w) := by simp [BZ]
        _ = B (v - l) (w : X) := by
          have hiq : i q = v - l := by simpa [q] using i_apply q
          rw [hiq, i_apply]
        _ = B v (w : X) - B l (w : X) := by simp only [map_sub, sub_apply]
        _ = -(B l (w : X)) := by rw [hv.2 w]; ring
        _ = LZ w := by simp [LZ, i_apply]
    have hqz : q = z := hzu q hqsol
    calc
      v = l + (v - l) := by abel
      _ = l + (q : X) := by rfl
      _ = l + (z : X) := by rw [hqz]
      _ = u := rfl

theorem exists_unique_affine_minimizer_of_symm_coercive_on
    (Z : ClosedSubmodule ℝ X) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u)
    (hB : ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖z‖ ^ 2 ≤ B z z) (l : X) :
    ∃! u : X, (u - l) ∈ Z ∧ ∀ v : X, (v - l) ∈ Z → B u u ≤ B v v := by
  rcases hB with ⟨c, hc, hcz⟩
  have hB' : ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖z‖ ^ 2 ≤ B z z := ⟨c, hc, hcz⟩
  rcases exists_unique_stationary_affine_of_coercive_on Z B hB' l with
    ⟨u, hu, _⟩
  have hquad (x y : X) : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, add_apply]
    ring
  have hminU : ∀ v : X, (v - l) ∈ Z → B u u ≤ B v v := by
    intro v hv
    have hqmem : v - u ∈ Z.toSubmodule := by
      have h : (v - l) - (u - l) ∈ Z.toSubmodule := Z.toSubmodule.sub_mem hv hu.1
      have heq : (v - l) - (u - l) = v - u := by abel
      rw [← heq]
      exact h
    let q : Z := ⟨v - u, hqmem⟩
    have hvEq : v = u + (q : X) := by change v = u + (v - u); abel
    have hcross0 : B u (q : X) = 0 := hu.2 q
    have hcross1 : B (q : X) u = 0 := by rw [hsymm (q : X) u]; exact hcross0
    have hqnonneg : 0 ≤ B (q : X) (q : X) :=
      (mul_nonneg hc.le (sq_nonneg ‖(q : X)‖)).trans (hcz q)
    calc
      B u u = B u u := rfl
      _ ≤ B v v := by
        rw [hvEq, hquad, hcross0, hcross1]
        linarith
  refine ⟨u, ⟨hu.1, hminU⟩, ?_⟩
  intro v hv
  have hEqEnergy : B u u = B v v := le_antisymm (hminU v hv.1) (hv.2 u hu.1)
  have hqmem : v - u ∈ Z.toSubmodule := by
    have h : (v - l) - (u - l) ∈ Z.toSubmodule := Z.toSubmodule.sub_mem hv.1 hu.1
    have heq : (v - l) - (u - l) = v - u := by abel
    rw [← heq]
    exact h
  let q : Z := ⟨v - u, hqmem⟩
  have hvEq : v = u + (q : X) := by change v = u + (v - u); abel
  have hcross0 : B u (q : X) = 0 := hu.2 q
  have hcross1 : B (q : X) u = 0 := by rw [hsymm (q : X) u]; exact hcross0
  have hqEnergy : B (q : X) (q : X) = 0 := by
    have hqexpand : B v v = B u u + B (q : X) (q : X) := by
      calc
        B v v = B (u + (q : X)) (u + (q : X)) := by rw [hvEq]
        _ = B u u + B u (q : X) + B (q : X) u + B (q : X) (q : X) := hquad u q
        _ = B u u + B (q : X) (q : X) := by rw [hcross0, hcross1]; ring
    linarith
  have hnorm : ‖(q : X)‖ = ‖q‖ := Submodule.norm_coe q
  have hcoercive : c * ‖(q : X)‖ ^ 2 ≤ B (q : X) (q : X) := by
    rw [hnorm]
    exact hcz q
  have hqnorm : ‖(q : X)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖(q : X)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hle0 : c * ‖(q : X)‖ ^ 2 ≤ 0 := by simpa [hqEnergy] using hcoercive
    have hgt0 : 0 < c * ‖(q : X)‖ ^ 2 := mul_pos hc (pow_pos hpos 2)
    exact (not_lt_of_ge hle0) hgt0
  have hqzero : (q : X) = 0 := norm_eq_zero.mp hqnorm
  have hvu : v - u = 0 := by simpa [q] using hqzero
  exact sub_eq_zero.mp hvu

end PaperFormalization.Internal

end
