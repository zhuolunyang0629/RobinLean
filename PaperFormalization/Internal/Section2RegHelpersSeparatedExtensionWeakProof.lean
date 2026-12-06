module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff Distributions
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The separated indicator pair has the zero extended weak gradient. -/
theorem section2_h1_zero_extend_weak
    {n : ℕ} (D : Fin 2 → O n) (i : Fin 2)
    (hgap : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (E n)),
      ∀ y ∈ (D 1 : Set (E n)), η ≤ dist x y)
    (u : ↥(h1_subspace (D i))) :
    let V : O n := D 0 ⊔ D 1
    has_weak_gradient_on V
      ((D i : Set (E n)).indicator (u.val.fst : E n → ℝ))
      ((D i : Set (E n)).indicator (u.val.snd : E n → E n)) := by
  classical
  dsimp only
  let V : O n := D 0 ⊔ D 1
  let hD : ∀ j : Fin 2, (D j : Set (E n)) ⊆ (V : Set (E n)) := by
    intro j
    fin_cases j <;> simp [V]
  let F : E n → ℝ := (D i : Set (E n)).indicator (u.val.fst : E n → ℝ)
  let H : E n → E n := (D i : Set (E n)).indicator (u.val.snd : E n → E n)
  have hF : MemLp F 2 (volume.restrict (V : Set (E n))) := by
    change MemLp ((D i : Set (E n)).indicator (u.val.fst : E n → ℝ))
      2 (volume.restrict (V : Set (E n)))
    rw [memLp_indicator_iff_restrict
      (D i).isOpen.measurableSet.nullMeasurableSet]
    rw [Measure.restrict_restrict_of_subset (hD i)]
    exact Lp.memLp u.val.fst
  have hH : MemLp H 2 (volume.restrict (V : Set (E n))) := by
    change MemLp ((D i : Set (E n)).indicator (u.val.snd : E n → E n))
      2 (volume.restrict (V : Set (E n)))
    rw [memLp_indicator_iff_restrict
      (D i).isOpen.measurableSet.nullMeasurableSet]
    rw [Measure.restrict_restrict_of_subset (hD i)]
    exact Lp.memLp u.val.snd
  have hweak : has_weak_gradient_on V F H := by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
      (hF.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (hH.locallyIntegrable one_le_two), ?_⟩
    intro v φ
    let K : Set (E n) := tsupport φ ∩ closure (D i : Set (E n))
    have hKcompact : IsCompact K := by
      apply φ.hasCompactSupport.inter_right
      exact isClosed_closure
    have hKsubset : K ⊆ (D i : Set (E n)) := by
      intro x hx
      have hxV : x ∈ (V : Set (E n)) := φ.tsupport_subset hx.1
      have hclDisj : Disjoint (closure (D 0 : Set (E n)))
          (closure (D 1 : Set (E n))) := by
        obtain ⟨η, hη, hsep⟩ := hgap
        rw [Set.disjoint_left]
        intro y hy0 hy1
        have hdist := phase_dist_closures hsep y hy0 y hy1
        rw [dist_self] at hdist
        exact (not_le_of_gt hη) hdist
      rcases hxV with hx0 | hx1
      · fin_cases i
        · exact hx0
        · have : x ∈ closure (D 1 : Set (E n)) ∩ closure (D 0 : Set (E n)) :=
            ⟨hx.2, subset_closure hx0⟩
          exact False.elim (Set.disjoint_left.mp hclDisj.symm this.1 this.2)
      · fin_cases i
        · have : x ∈ closure (D 0 : Set (E n)) ∩ closure (D 1 : Set (E n)) :=
            ⟨hx.2, subset_closure hx1⟩
          exact False.elim (Set.disjoint_left.mp hclDisj this.1 this.2)
        · exact hx1
    obtain ⟨χ, hχ, hcχ, hsχ, hχone, _, hχgrad⟩ :=
      exists_contDiff_compact_cutoff_of_isCompact hKcompact hKsubset
    let ψ : TestFunction (D i) ℝ ⊤ :=
      ⟨fun x => χ x * φ x, hχ.mul φ.contDiff, hcχ.mul_right,
        (tsupport_mul_subset_left).trans hsχ⟩
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    have hφdiff : Differentiable ℝ φ := (φ.contDiff.of_le (by simp)).differentiable_one
    have hφderiv (x : E n) :
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x =
          fderiv ℝ φ x v := by
      rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ le_top]
    have hψderiv (x : E n) :
        (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x =
          χ x * fderiv ℝ φ x v + φ x * fderiv ℝ χ x v := by
      rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le ψ le_top]
      change fderiv ℝ (fun x => χ x * φ x) x v = _
      rw [fderiv_fun_mul (hχ1.differentiable_one x) (hφdiff x)]
      rfl
    have hgrad_support : tsupport (gradient χ) ⊆ tsupport χ := by
      change tsupport
        ((InnerProductSpace.toDual ℝ (E n)).symm ∘ fderiv ℝ χ) ⊆ tsupport χ
      exact (tsupport_comp_subset
        (map_zero (InnerProductSpace.toDual ℝ (E n)).symm) (fderiv ℝ χ)).trans
          (tsupport_fderiv_subset ℝ)
    have hgrad (x : E n) : inner ℝ v (gradient χ x) = fderiv ℝ χ x v := by
      rw [real_inner_comm, inner_gradient_left]
    have hχat (x : E n) (hx : x ∈ K) : χ x = 1 :=
      (hχone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have htestL (x : E n) : φ x * inner ℝ v (H x) =
        (ψ : E n → ℝ) x * inner ℝ v (u.val.snd x) := by
      change φ x * inner ℝ v
          ((D i : Set (E n)).indicator (u.val.snd : E n → E n) x) =
        χ x * φ x * inner ℝ v (u.val.snd x)
      by_cases hx : x ∈ (D i : Set (E n))
      · have heq : x ∈ tsupport φ → x ∈ K := fun h => ⟨h, subset_closure hx⟩
        by_cases hφ : x ∈ tsupport φ
        · rw [Set.indicator_of_mem hx, hχat x (heq hφ)]
          simp
        · have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hφ
          rw [Set.indicator_of_mem hx]
          simp [hφzero]
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsχ h))
        rw [Set.indicator_of_notMem hx]
        simp [hχzero]
    have htestR (x : E n) :
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x * F x =
          (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x *
            (u.val.fst : E n → ℝ) x := by
      change (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x *
          ((D i : Set (E n)).indicator (u.val.fst : E n → ℝ) x) =
        (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x *
          (u.val.fst : E n → ℝ) x
      by_cases hx : x ∈ (D i : Set (E n))
      · by_cases hφ : x ∈ tsupport φ
        · have hχx := hχat x (show x ∈ K from ⟨hφ, subset_closure hx⟩)
          have hχgx := hχgrad x (show x ∈ K from ⟨hφ, subset_closure hx⟩)
          have hχdx : fderiv ℝ χ x v = 0 := by rw [← hgrad, hχgx]; simp
          rw [Set.indicator_of_mem hx, hφderiv, hψderiv, hχx, hχdx]
          simp
        · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hφ
          have hφdx : fderiv ℝ φ x v = 0 := by
            rw [fderiv_of_notMem_tsupport ℝ hφ]
            simp
          rw [Set.indicator_of_mem hx, hφderiv, hψderiv, hφx, hφdx]
          simp
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsχ h))
        have hgradzero : gradient χ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          exact fun h => hx (hsχ (hgrad_support h))
        have hχdx : fderiv ℝ χ x v = 0 := by rw [← hgrad, hgradzero]; simp
        have hψzero :
            (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x = 0 := by
          rw [hψderiv, hχzero, hχdx]
          simp
        rw [Set.indicator_of_notMem hx, hφderiv, hψzero]
        simp
    have hleft : (∫ x, φ x * inner ℝ v (H x) ∂volume) =
        ∫ x, (ψ : E n → ℝ) x * inner ℝ v (u.val.snd x) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall htestL)
    have hint : (∫ x, (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x *
        (u.val.fst : E n → ℝ) x ∂volume) =
        ∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x * F x ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => (htestR x).symm))
    calc
      (∫ x, φ x * inner ℝ v (H x) ∂volume) =
          ∫ x, (ψ : E n → ℝ) x * inner ℝ v (u.val.snd x) ∂volume := hleft
      _ = -(∫ x, (TestFunction.lineDerivCLM ℝ v ψ : TestFunction (D i) ℝ ⊤) x *
          (u.val.fst : E n → ℝ) x ∂volume) := u.property.2.2 v ψ
      _ = -(∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x * F x ∂volume) := by
        exact congrArg Neg.neg hint
  exact hweak

end PaperFormalization.Internal

end
