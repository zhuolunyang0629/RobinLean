module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
import PaperFormalization.Internal.SmoothH1
import PaperFormalization.Internal.WeakGradientBasic

/-!
# Ambient smooth compact functions in the adopted H¹ graph

Whole-space smooth test functions determine actual scalar and classical-gradient
L² classes on every open domain. These pairs give a linear map into the adopted
H¹ graph, whose range consists exactly of the elements represented by ambient
smooth compactly supported functions. No realization map is selected publicly.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- There is a linear realization of whole-space smooth test functions in the
adopted H¹ graph. Both coordinates have their actual classical representatives,
and the range is exactly the ambient smooth compactly representable family. -/
theorem exists_linearMap_testFunction_h1_subspace
    {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ e : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        ℝ ⊤ →ₗ[ℝ] h1_subspace Ω,
      (∀ φ,
        ((e φ).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ ∧
        ((e φ).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient φ) ∧
      (∀ u : h1_subspace Ω,
        u ∈ LinearMap.range e ↔
          ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
            ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
            (u.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
              volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) := by
  let P := TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤
  have hC1 (φ : P) : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hscalar (φ : P) :
      MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hgradient (φ : P) :
      MemLp (gradient φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hcont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hC1 φ).continuous_fderiv one_ne_zero)
    have hcompact : HasCompactSupport (gradient φ) :=
      (φ.hasCompactSupport.fderiv ℝ).comp_left
        (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
    exact (hcont.memLp_of_hasCompactSupport hcompact).restrict _
  let e₀ (φ : P) : h1_subspace Ω :=
    ⟨WithLp.toLp 2 ((hscalar φ).toLp φ, (hgradient φ).toLp (gradient φ)), by
      change has_weak_gradient_on Ω ((hscalar φ).toLp φ)
        ((hgradient φ).toLp (gradient φ))
      exact (has_weak_gradient_on_congr_ae
        (hscalar φ).coeFn_toLp (hgradient φ).coeFn_toLp).mpr
          (has_weak_gradient_on_gradient_of_contDiff Ω (hC1 φ))⟩
  have hrepr (φ : P) :
      ((e₀ φ).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ ∧
      ((e₀ φ).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient φ :=
    ⟨(hscalar φ).coeFn_toLp, (hgradient φ).coeFn_toLp⟩
  have hext {u v : h1_subspace Ω} (h : u.val.fst = v.val.fst) : u = v :=
    injective_fst_weak_gradient_lp_pair h
  let e : P →ₗ[ℝ] h1_subspace Ω :=
    { toFun := e₀
      map_add' := by
        intro φ ψ
        apply hext
        change (e₀ (φ + ψ)).val.fst = (e₀ φ).val.fst + (e₀ ψ).val.fst
        apply Lp.ext
        exact (hrepr (φ + ψ)).1.trans
          ((Lp.coeFn_add (e₀ φ).val.fst (e₀ ψ).val.fst).trans
            ((hrepr φ).1.add (hrepr ψ).1)).symm
      map_smul' := by
        intro c φ
        apply hext
        change (e₀ (c • φ)).val.fst = c • (e₀ φ).val.fst
        apply Lp.ext
        exact (hrepr (c • φ)).1.trans
          ((Lp.coeFn_smul c (e₀ φ).val.fst).trans
            ((hrepr φ).1.fun_comp (fun r : ℝ ↦ c • r))).symm }
  refine ⟨e, hrepr, ?_⟩
  intro u
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, φ.contDiff, φ.hasCompactSupport, ?_⟩
    rw [← hφ]
    exact (hrepr φ).1
  · rintro ⟨f, hf, hcf, huf⟩
    let φ : P := ⟨f, hf, hcf, by simp⟩
    refine ⟨φ, ?_⟩
    apply hext
    apply Lp.ext
    exact (hrepr φ).1.trans huf.symm

end PaperFormalization.Internal

end
