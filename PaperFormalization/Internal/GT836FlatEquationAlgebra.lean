module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# V04b helper: coordinate expansion of the transformed flux

`J · φ'(M g) = ∑ᵢ ∑ₖ (J ∑ₗ (M eₗ)ᵢ (M eₗ)ₖ) (N† g)ₖ φ'(eᵢ)` whenever `N ∘ M = id`: the integrand identity
behind `A = |det DΨ| · Dχ Dχᵀ` in the change of variables `x = Ψ y`.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

section V04bAlgebra

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Coordinate expansion of `φ' (M M† w)`. -/
theorem gt836_v04b_integrand_eq (M N : 𝔼 →L[ℝ] 𝔼)
    (hNM : N.comp M = ContinuousLinearMap.id ℝ 𝔼) (φ' : 𝔼 →L[ℝ] ℝ) (g : 𝔼) (J : ℝ) :
    J * φ' (M g) = ∑ i : Fin n, ∑ k : Fin n,
      (J * ∑ l : Fin n, (M (PiLp.single 2 l (1 : ℝ))) i * (M (PiLp.single 2 l (1 : ℝ))) k) *
        (ContinuousLinearMap.adjoint N g) k * φ' (PiLp.single 2 i (1 : ℝ)) := by
  set w := ContinuousLinearMap.adjoint N g with hw
  have hg : ContinuousLinearMap.adjoint M w = g := by
    have h := congrArg ContinuousLinearMap.adjoint hNM
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h
    have := congrArg (fun T : 𝔼 →L[ℝ] 𝔼 => T g) h
    simpa [hw] using this
  have hexp : ∀ v : 𝔼, φ' v = ∑ i : Fin n, v i * φ' (PiLp.single 2 i (1 : ℝ)) := by
    intro v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [map_sum, map_smul]
  have hadj : ∀ l : Fin n, (ContinuousLinearMap.adjoint M w) l =
      ∑ k : Fin n, (M (PiLp.single 2 l (1 : ℝ))) k * w k := by
    intro l
    have h1 := ContinuousLinearMap.adjoint_inner_right M (PiLp.single 2 l (1 : ℝ)) w
    rw [← EuclideanSpace.single, EuclideanSpace.inner_single_left] at h1
    simp only [map_one, one_mul] at h1
    rw [h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hMv : ∀ i : Fin n, (M (ContinuousLinearMap.adjoint M w)) i =
      ∑ l : Fin n, (ContinuousLinearMap.adjoint M w) l * (M (PiLp.single 2 l (1 : ℝ))) i := by
    intro i
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ContinuousLinearMap.adjoint M w)]
    simp [map_sum, map_smul]
  rw [← hg, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hMv i]
  simp only [hadj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end V04bAlgebra

end PaperFormalization.Internal

end
