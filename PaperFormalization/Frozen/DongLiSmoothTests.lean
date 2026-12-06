module

public import PaperFormalization.Internal.DongLiCarriers
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! Literal definition from Dong–Li, J. Funct. Anal. 281 (2021) 109167; the conventions are those listed in the module docstring of `PaperFormalization/External/dongli_thm26_identity.lean`. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal
def dongli_smooth_tests (d : ℕ) : Submodule ℝ (dongli_E d → ℝ) :=
  { carrier := {ψ | ContDiff ℝ ∞ ψ}
    zero_mem' := contDiff_const (𝕜 := ℝ) (n := ∞) (E := dongli_E d) (c := (0 : ℝ))
    add_mem' := fun {f g} hf hg => ContDiff.add (𝕜 := ℝ) (n := ∞) (f := f) (g := g) hf hg
    smul_mem' := fun c f hf => ContDiff.const_smul (𝕜 := ℝ) (n := ∞) (f := f) c hf }

end PaperFormalization.Internal
end
