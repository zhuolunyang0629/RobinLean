module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases

/-! # Theorem 1.2, setup core, Lemma 5.6 part: helpers

The datum `x₁` is `C^{1,1}` near `∂B₅` (`O = univ`), the face-datum identification face identity in the coordinates `t7Lift`
of the unit configuration, and the monotonicity of the bound `C‖t‖^{1+β}` in `(β, C)` for `‖t‖ ≤ 1`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- A coordinate function is `C^{1,1}` on `univ` (its derivative is constant). -/
theorem section7_setupL56_coord_c11 (n : ℕ) (j : Fin n) (S : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ S ⊆ O ∧
      ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => x j) O ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x j)) O := by
  have hf : (fun x : EuclideanSpace ℝ (Fin n) => x j) =
      ⇑(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext x
    rfl
  have hfd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x j) =
      fun _ => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext x
    rw [hf]
    exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).fderiv
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, 0, ?_⟩
  · rw [hf]
    exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffOn
  · rw [hfd]
    exact (LipschitzWith.const _).lipschitzOnWith

/-- The face-datum identification in the coordinates of the unit configuration: the face point over `t` is `t7Lift t (±ε/2 ± h(|t|))`. -/
theorem section7_setupL56_face {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)) (ε : ℝ) (vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hlink : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      Q x = WithLp.toLp 2 (t, z) ↔ x = t7Lift n t z)
    (hh : t7_graphs n (1 / 2) h)
    (hg : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g i t = vM (0 + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) :
    ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g i t = vM (t7Lift n t ((if i = 0 then ε / 2 else -ε / 2) + (if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖))) := by
  intro i t ht
  rw [hg i t ht, zero_add, hh i t ht]
  congr 1
  exact (hlink _ _ _).1 (LinearIsometryEquiv.apply_symm_apply Q _)

/-- `C‖t‖^{1+β}` is monotone in `C` and antitone in `β` for `‖t‖ ≤ 1`. -/
theorem section7_setupL56_pow_mono {G C C' x : ℝ} {β β' : ℝ≥0} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hββ : β' ≤ β) (hC : 0 ≤ C) (hCC : C ≤ C') (hG : |G| ≤ C * x ^ (1 + (β : ℝ))) :
    |G| ≤ C' * x ^ (1 + (β' : ℝ)) := by
  have hb : (β' : ℝ) ≤ β := hββ
  have h1 : x ^ (1 + (β : ℝ)) ≤ x ^ (1 + (β' : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by positivity) (by linarith)
  have h2 : 0 ≤ x ^ (1 + (β' : ℝ)) := Real.rpow_nonneg hx0 _
  calc |G| ≤ C * x ^ (1 + (β : ℝ)) := hG
    _ ≤ C * x ^ (1 + (β' : ℝ)) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C' * x ^ (1 + (β' : ℝ)) := mul_le_mul_of_nonneg_right hCC h2

/-- The two conductivities are bounded below by their minimum. -/
theorem section7_setupL56_min_le (k : Fin 2 → ℝ) : ∀ i, min (k 0) (k 1) ≤ k i := by
  intro i
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

end PaperFormalization.Internal

end
