module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Nonvacuity witness for the proposed Dong Corollary 2.7 external input (v2)

The proposed external input `PaperFormalization.External.Dong27Laminate` (Dong, arXiv:1201.5146v1,
elliptic Corollary 2.7, scalar instance) is not imported here. `dong27_nonvacuity` asserts every
instantiated hypothesis of its v2 proposition, with the smooth test class
`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`, at tangential dimension `d = 1` (spatial dimension 2). The
lemma `dong27_test_class_nontrivial` shows that this test class contains a nonzero bump supported in
the unit ball, so the weak-equation hypothesis is not satisfied vacuously.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Every instantiated hypothesis of the fixed Dong Corollary 2.7 scalar candidate holds at
spatial dimension `1 + 1` (Lean tangential dimension `d = 1`), `β = 1/2`, `ν = K = 1`,
`M_A = M_B = 0`, `W = B₁`, `A ≡ I`, `B = b = g = 0`, `c = f = 0` and `u = 0` in the frozen H¹
carrier. The premises are copied from the candidate in order, with `→` replaced by `∧`. -/
theorem dong27_nonvacuity :
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let pointSup := fun {n : ℕ} {F : Type} [NormedAddCommGroup F]
    (S : Set (E n)) (f : E n → F) =>
  ⨆ x : S, ENNReal.ofReal ‖f x‖
let partialHolder := fun {n : ℕ} {F : Type} [NormedAddCommGroup F]
    (β : NNReal) (S : Set (E n)) (z : E n → ℝ) (f : E n → F) =>
  ⨆ x : S, ⨆ y : S, ⨆ (_ : x ≠ y), ⨆ (_ : z x = z y),
    ENNReal.ofReal (‖f x - f y‖ / dist (x : E n) (y : E n) ^ (β : ℝ))
let d : ℕ := 1
let β : NNReal := 1 / 2
let ν : ℝ := 1
let K : ℝ := 1
let M_A : NNReal := 0
let M_B : NNReal := 0
let W : TopologicalSpace.Opens (E (d + 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
let A : E (d + 1) → EuclideanSpace ℝ (Fin (d + 1) × Fin (d + 1)) :=
  fun _ => WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then 1 else 0)
let B : E (d + 1) → E (d + 1) := fun _ => 0
let b : E (d + 1) → E (d + 1) := fun _ => 0
let g : E (d + 1) → E (d + 1) := fun _ => 0
let c : E (d + 1) → ℝ := fun _ => 0
let f : E (d + 1) → ℝ := fun _ => 0
let u : ↥(PaperFormalization.Sobolev.h1_subspace W) := 0
let S := (W : Set (E (d + 1)))
let μ := MeasureTheory.volume.restrict S
let z := fun x : E (d + 1) => x (Fin.last d)
let applyA := fun (x v : E (d + 1)) =>
  (WithLp.toLp 2 (fun α : Fin (d + 1) => ∑ j : Fin (d + 1), A x (α, j) * v j) : E (d + 1))
0 < β ∧ β < 1 ∧ 0 < ν ∧ 0 < K ∧
(W : Set (E (d + 1))) = Metric.ball 0 1 ∧
MeasureTheory.AEStronglyMeasurable A μ ∧ MeasureTheory.AEStronglyMeasurable B μ ∧
MeasureTheory.AEStronglyMeasurable b μ ∧ MeasureTheory.AEStronglyMeasurable c μ ∧
MeasureTheory.AEStronglyMeasurable g μ ∧ MeasureTheory.AEStronglyMeasurable f μ ∧
(∀ x ∈ S, (∀ α j : Fin (d + 1), |A x (α, j)| ≤ ν⁻¹ ∧ |A x (α, j)| ≤ K) ∧
  ∀ ξ : E (d + 1), ν * ‖ξ‖ ^ 2 ≤
    ∑ α : Fin (d + 1), ∑ j : Fin (d + 1), A x (α, j) * ξ α * ξ j) ∧
(∀ x ∈ S, (∀ α : Fin (d + 1), |B x α| ≤ K ∧ |b x α| ≤ K) ∧ |c x| ≤ K) ∧
partialHolder β S z A ≤ (M_A : ENNReal) ∧
partialHolder β S z B ≤ (M_B : ENNReal) ∧
pointSup S g + partialHolder β S z g < (⊤ : ENNReal) ∧
MeasureTheory.eLpNorm f ⊤ μ < (⊤ : ENNReal) ∧
(∀ ψ : E (d + 1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
  tsupport ψ ⊆ S →
  (MeasureTheory.integral μ (fun x =>
    (fderiv ℝ ψ x) (applyA x (u.val.snd x) + u.val.fst x • B x - g x))) =
    MeasureTheory.integral μ (fun x =>
      ((∑ α : Fin (d + 1), b x α * u.val.snd x α) +
        c x * u.val.fst x - f x) * ψ x)) := by
  intro E pointSup partialHolder d β ν K M_A M_B W A B b g c f u S μ z applyA
  have hfst : (u.val.fst : E (d + 1) → ℝ) =ᵐ[μ] 0 := Lp.coeFn_zero _ _ _
  have hsnd : (u.val.snd : E (d + 1) → E (d + 1)) =ᵐ[μ] 0 := Lp.coeFn_zero _ _ _
  refine ⟨by norm_num [β], by norm_num [β], by norm_num [ν], by norm_num [K], rfl,
    aestronglyMeasurable_const, aestronglyMeasurable_const,
    aestronglyMeasurable_const, aestronglyMeasurable_const,
    aestronglyMeasurable_const, aestronglyMeasurable_const,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun α j => ?_, fun ξ => ?_⟩
    · simp only [A, ν, K]
      split_ifs <;> norm_num
    · simp only [A, ν, d]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_succ, pow_two]
  · intro x _
    simp [B, b, c, K]
  · exact iSup_le fun x => iSup_le fun y => iSup_le fun _ => iSup_le fun _ => by simp [A]
  · exact iSup_le fun x => iSup_le fun y => iSup_le fun _ => iSup_le fun _ => by simp [B]
  · refine lt_of_le_of_lt (b := (0 : ENNReal)) ?_ ENNReal.zero_lt_top
    refine (add_le_add (iSup_le fun x => ?_)
      (iSup_le fun x => iSup_le fun y => iSup_le fun _ => iSup_le fun _ => ?_)).trans_eq
        (add_zero 0) <;> simp [g]
  · simp [f]
  · intro ψ _ _ _
    calc
      _ = MeasureTheory.integral μ (fun _ => (0 : ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hfst, hsnd] with x hx1 hx2
        simp [hx1, hx2, applyA, B, g]
        exact (fderiv ℝ ψ x).map_zero
      _ = _ := by
        rw [integral_zero]
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [hfst, hsnd] with x hx1 hx2
        simp [hx1, hx2, b, c, f]

end PaperFormalization.Internal

end
