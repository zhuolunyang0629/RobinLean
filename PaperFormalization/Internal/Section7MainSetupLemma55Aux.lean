module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import PaperFormalization.Internal.Section7MainSetupALinf
public import PaperFormalization.Internal.Section5MainSetupAux

/-! # Theorem 1.2, setup core, Lemma 5.5 part: auxiliary lemmas

Locality of `fderiv`, of the sup-norm and of the Hölder seminorm on an open set, the `C^{1,1}` datum `x₁`,
and the transfer of the Lemma 5.5 bound from `vMinus` to the inclusion representative `vM`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section7_l55_fderiv_eqOn {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} (heq : Set.EqOn v w S) :
    Set.EqOn (fderiv ℝ v) (fderiv ℝ w) S := fun x hx =>
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) heq)

theorem section7_l55_holder_congr {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (β : ℝ≥0)
    {F G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)} (heq : Set.EqOn F G S) :
    section3HolderSeminorm β S F = section3HolderSeminorm β S G := by
  have : (fun x : S => F x) = fun x : S => G x := funext fun x => heq x.2
  unfold section3HolderSeminorm
  rw [this]

theorem section7_l55_sup_congr {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {F G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)} (heq : Set.EqOn F G S) :
    section3SupNorm S F = section3SupNorm S G := by
  unfold section3SupNorm
  refine iSup_congr fun x => ?_
  rw [heq x.2]

/-- The Lemma 5.5 bound for `vMinus` transfers to any `vM` agreeing with it on the open set `S`. -/
theorem section7_l55_transfer {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {vM vMinus : EuclideanSpace ℝ (Fin n) → ℝ} (heq : Set.EqOn vM vMinus S) (β : ℝ≥0) {Y : ℝ≥0∞}
    (h : section3SupNorm S (fderiv ℝ vMinus) + section3HolderSeminorm β S (fderiv ℝ vMinus) ≤ Y) :
    section3SupNorm S (fderiv ℝ vM) + section3HolderSeminorm β S (fderiv ℝ vM) ≤ Y := by
  have hfd := section7_l55_fderiv_eqOn hS heq
  rwa [section7_l55_sup_congr hfd, section7_l55_holder_congr β hfd]

theorem section7_l55_coord_c11 (n : ℕ) (i : Fin n) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧
      frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => x i) O ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x i)) O := by
  have hf : (fun x : EuclideanSpace ℝ (Fin n) => x i) = ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    rfl
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, 0, ?_⟩
  · rw [hf]; exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffOn
  · have : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x i) = fun _ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      funext x; rw [hf]; exact ContinuousLinearMap.fderiv _
    rw [this]; exact (LipschitzWith.const _).lipschitzOnWith

end PaperFormalization.Internal

end
