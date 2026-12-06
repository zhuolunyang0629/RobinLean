module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.TraceLocalityRestriction

/-! # Continuous coordinates and pulled-back L² inner products -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BigOperators
namespace PaperFormalization.Internal
namespace Section2EnergyForm

variable {n : ℕ}
variable (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
variable (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))

/-- Continuous projection onto the exterior H¹ phase. -/
noncomputable def plus :
    ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) →L[ℝ]
      ↥(Sobolev.h1_subspace ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩) :=
  ((WithLp.fstL 2 ℝ _ _).comp
    (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule.subtypeL).codRestrict
    (Sobolev.h1_subspace ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩).toSubmodule (fun u => u.property.1)

/-- Continuous projection onto the inclusion-union H¹ phase. -/
noncomputable def minus :
    ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) →L[ℝ]
      ↥(Sobolev.h1_subspace (D 0 ⊔ D 1)) :=
  ((WithLp.sndL 2 ℝ _ _).comp
    (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule.subtypeL).codRestrict
    (Sobolev.h1_subspace (D 0 ⊔ D 1)).toSubmodule (fun u => u.property.2)

/-- The L² gradient coordinate of the closed H¹ graph. -/
noncomputable def gradient (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    ↥(Sobolev.h1_subspace W) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
  (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace W).toSubmodule.subtypeL

variable {α E P : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Pulling back the L² inner product gives a bounded bilinear form. -/
noncomputable def squareForm {μ : Measure α} (A : P →L[ℝ] Lp E 2 μ) : P →L[ℝ] P →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp A A

theorem squareForm_apply {μ : Measure α} (A : P →L[ℝ] Lp E 2 μ) (u v : P) :
    squareForm A u v = ∫ x, inner ℝ (A u x) (A v x) ∂μ :=
  L2.inner_def _ _

theorem squareForm_symm {μ : Measure α} (A : P →L[ℝ] Lp E 2 μ) (u v : P) :
    squareForm A u v = squareForm A v u :=
  show inner ℝ (A u) (A v) = inner ℝ (A v) (A u) from real_inner_comm (A v) (A u)

theorem squareForm_nonneg {μ : Measure α} (A : P →L[ℝ] Lp E 2 μ) (u : P) :
    0 ≤ squareForm A u u :=
  show 0 ≤ inner ℝ (A u) (A u) from real_inner_self_nonneg

/-- Identify the pulled-back inner product using a.e. representatives. -/
theorem squareForm_eq_integral {μ : Measure α} (A : P →L[ℝ] Lp E 2 μ)
    (f : P → α → E) (hf : ∀ u, (A u : α → E) =ᵐ[μ] f u) (u v : P) :
    squareForm A u v = ∫ x, inner ℝ (f u x) (f v x) ∂μ := by
  rw [squareForm_apply]
  apply integral_congr_ae
  filter_upwards [hf u, hf v] with x hx hy
  rw [hx, hy]

/-- The difference of two traces restricted to a common dominated measure. -/
theorem exists_jump_clm {μ ν κ : Measure α}
    (hμν : μ ≤ ν) (hμκ : μ ≤ κ)
    (A : P →L[ℝ] Lp ℝ 2 ν) (B : P →L[ℝ] Lp ℝ 2 κ) :
    ∃ J : P →L[ℝ] Lp ℝ 2 μ,
      ∀ u, (J u : α → ℝ) =ᵐ[μ] fun x => A u x - B u x := by
  exact (exists_lp_restriction_clm (E := ℝ) hμν).elim fun R hR =>
    (exists_lp_restriction_clm (E := ℝ) hμκ).elim fun S hS => by
      refine ⟨R.comp A - S.comp B, ?_⟩
      intro u
      exact (Lp.coeFn_sub _ _).trans ((hR.2 (A u)).sub (hS.2 (B u)))

/-- Diagonal conversion independent of the geometry and trace construction. -/
theorem diagonal_integrals (μ : Measure α) (ν σ : Fin 2 → Measure α)
    (a b : α → E) (j : Fin 2 → α → ℝ) (γ : ℝ) (k : Fin 2 → ℝ) :
    (∫ x, inner ℝ (a x) (a x) ∂μ) +
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (b x) (b x) ∂ν i) +
      (∑ i : Fin 2, γ⁻¹ * ∫ x, j i x * j i x ∂σ i) =
    (∫ x, ‖a x‖ ^ 2 ∂μ) +
      (∑ i : Fin 2, ∫ x, k i * ‖b x‖ ^ 2 ∂ν i) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, |j i x| ^ 2 ∂σ i := by
  simp only [real_inner_self_eq_norm_sq, sq_abs]
  simp only [pow_two]

/-- The finite weighted sum of the three families of pulled-back inner products. -/
noncomputable def weightedForm {μ : Measure α} {ν σ : Fin 2 → Measure α}
    (G : P →L[ℝ] Lp E 2 μ) (H : ∀ i, P →L[ℝ] Lp E 2 (ν i))
    (J : ∀ i, P →L[ℝ] Lp ℝ 2 (σ i)) (γ : ℝ) (k : Fin 2 → ℝ) : P →L[ℝ] P →L[ℝ] ℝ :=
  squareForm G + (∑ i : Fin 2, k i • squareForm (H i)) +
    ∑ i : Fin 2, γ⁻¹ • squareForm (J i)

theorem weightedForm_apply {μ : Measure α} {ν σ : Fin 2 → Measure α}
    (G : P →L[ℝ] Lp E 2 μ) (H : ∀ i, P →L[ℝ] Lp E 2 (ν i))
    (J : ∀ i, P →L[ℝ] Lp ℝ 2 (σ i)) (γ : ℝ) (k : Fin 2 → ℝ) (u v : P) :
    weightedForm G H J γ k u v = squareForm G u v +
      (∑ i : Fin 2, k i * squareForm (H i) u v) +
      ∑ i : Fin 2, γ⁻¹ * squareForm (J i) u v := by
  simp only [weightedForm, add_apply, sum_apply, smul_apply, smul_eq_mul]

theorem weightedForm_symm {μ : Measure α} {ν σ : Fin 2 → Measure α}
    (G : P →L[ℝ] Lp E 2 μ) (H : ∀ i, P →L[ℝ] Lp E 2 (ν i))
    (J : ∀ i, P →L[ℝ] Lp ℝ 2 (σ i)) (γ : ℝ) (k : Fin 2 → ℝ) (u v : P) :
    weightedForm G H J γ k u v = weightedForm G H J γ k v u := by
  simp only [weightedForm_apply, squareForm_symm (u := u) (v := v)]

theorem weightedForm_nonneg {μ : Measure α} {ν σ : Fin 2 → Measure α}
    (G : P →L[ℝ] Lp E 2 μ) (H : ∀ i, P →L[ℝ] Lp E 2 (ν i))
    (J : ∀ i, P →L[ℝ] Lp ℝ 2 (σ i)) (γ : ℝ) (k : Fin 2 → ℝ)
    (hγ : 0 < γ) (hk : ∀ i, 0 < k i) (u : P) :
    0 ≤ weightedForm G H J γ k u u := by
  rw [weightedForm_apply]
  exact add_nonneg
    (add_nonneg (squareForm_nonneg G u)
      (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hk i)) (squareForm_nonneg _ u)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hγ)) (squareForm_nonneg _ u))

theorem weightedForm_eq_integral {μ : Measure α} {ν σ : Fin 2 → Measure α}
    (G : P →L[ℝ] Lp E 2 μ) (H : ∀ i, P →L[ℝ] Lp E 2 (ν i))
    (J : ∀ i, P →L[ℝ] Lp ℝ 2 (σ i)) (γ : ℝ) (k : Fin 2 → ℝ)
    (a b : P → α → E) (j : Fin 2 → P → α → ℝ)
    (ha : ∀ u, (G u : α → E) =ᵐ[μ] a u)
    (hb : ∀ i u, (H i u : α → E) =ᵐ[ν i] b u)
    (hj : ∀ i u, (J i u : α → ℝ) =ᵐ[σ i] j i u) (u v : P) :
    weightedForm G H J γ k u v =
      (∫ x, inner ℝ (a u x) (a v x) ∂μ) +
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (b u x) (b v x) ∂ν i) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, j i u x * j i v x ∂σ i := by
  rw [weightedForm_apply, squareForm_eq_integral G a ha]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [squareForm_eq_integral (H i) b (hb i), integral_const_mul]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [squareForm_eq_integral (J i) (j i) (hj i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change j i v x * j i u x = j i u x * j i v x
      exact mul_comm _ _

end Section2EnergyForm
end PaperFormalization.Internal

end
