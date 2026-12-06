module
public import PaperFormalization.Frozen.EvansC1Boundary
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm
/-!
Evans, Partial Differential Equations, second edition, AMS 2010, first printing,
Section 5.6.2, Theorem 5, p. 283 (proof pp. 283-284). Norms: pp. 254-255 and 259;
weak derivative: p. 256; C1 boundary: Appendix C.1, p. 710. DOI 10.1090/gsm/019.
The boundary predicate uses the orthogonal reading of Appendix C.1.
-/

public section
namespace PaperFormalization.External
axiom evans_morrey :
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let wpNorm := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
    (p : ENNReal) (u : E n → ℝ) (g : E n → E n) =>
  let μ := MeasureTheory.volume.restrict (W : Set (E n))
  if p = (⊤ : ENNReal) then MeasureTheory.eLpNorm u ⊤ μ + (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) ⊤ μ))
  else (MeasureTheory.eLpNorm u p μ ^ p.toReal +
    (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) p μ ^ p.toReal))) ^ (1 / p.toReal)
∀ (n : ℕ), 0 < n → ∀ (p : ENNReal), (n : ENNReal) < p →
∀ (W : TopologicalSpace.Opens (E n)),
  Bornology.IsBounded (W : Set (E n)) → PaperFormalization.Geometry.evans_c1_boundary W →
  ∃ C : ℝ, 0 < C ∧
  ∀ (u : E n → ℝ) (g : E n → E n),
    PaperFormalization.Sobolev.has_weak_gradient_on W u g →
    MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (W : Set (E n))) →
    MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (W : Set (E n))) →
    ∃ v : E n → ℝ,
      Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (W : Set (E n)))) v u ∧
      (⨆ x : W, ENNReal.ofReal |v x|) +
        eHolderNorm (if p = (⊤ : ENNReal) then 1 else Real.toNNReal (1 - (n : ℝ) / p.toReal))
          (fun x : W => v x) ≤
        ENNReal.ofReal C * wpNorm W p u g
end PaperFormalization.External
end
