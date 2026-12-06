module

public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Exponent choice and set-monotonicity of Hölder seminorm for the inclusion Hölder estimate -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- Monotonicity of the all-pairs Hölder seminorm in the set. -/
theorem section2_holder_seminorm_mono_set {d : ℕ} {F : Type*} [PseudoEMetricSpace F] (β : ℝ≥0)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    PaperFormalization.Section3.section3HolderSeminorm β S f ≤
      PaperFormalization.Section3.section3HolderSeminorm β T f := by
  unfold PaperFormalization.Section3.section3HolderSeminorm eHolderNorm
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  intro x y
  exact hC (Set.inclusion hST x) (Set.inclusion hST y)

/-- Monotonicity of the extended sup norm in the set. -/
theorem section2_sup_norm_mono_set {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    PaperFormalization.Section3.section3SupNorm S f ≤
      PaperFormalization.Section3.section3SupNorm T f :=
  iSup_le fun x => le_iSup (fun y : T => ENNReal.ofReal ‖f y‖) (Set.inclusion hST x)

end PaperFormalization.Internal

end
