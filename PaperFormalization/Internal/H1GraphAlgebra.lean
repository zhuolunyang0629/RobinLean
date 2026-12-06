module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.ProdLp
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientLinear
import PaperFormalization.Internal.H1Representative

/-!
# Algebra and norm of the literal L² weak-gradient graph

The weak relation on scalar/vector L² pairs is preserved by zero, addition,
and real scalar multiplication. The WithLp 2 norm is the actual sum of the
two squared L² norms, expressed by restricted integrals. On the literal
graph subtype the first projection is injective. No H¹ carrier is defined.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
variable {p q : WithLp 2
  (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}

/-- The zero scalar/vector L² pair satisfies the actual weak relation. -/
theorem has_weak_gradient_on_lp_pair_zero :
    has_weak_gradient_on Ω
      (0 : WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).fst
      (0 : WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).snd := by
  rw [WithLp.zero_fst, WithLp.zero_snd]
  exact (has_weak_gradient_on_congr_ae
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).mpr
      has_weak_gradient_on_zero

/-- L² pair addition preserves the weak relation, using AE representative
transport rather than pointwise identification of L² operations. -/
theorem has_weak_gradient_on_lp_pair_add
    (hp : has_weak_gradient_on Ω p.fst p.snd)
    (hq : has_weak_gradient_on Ω q.fst q.snd) :
    has_weak_gradient_on Ω (p + q).fst (p + q).snd := by
  rw [WithLp.add_fst, WithLp.add_snd]
  exact (has_weak_gradient_on_congr_ae
    (Lp.coeFn_add p.fst q.fst) (Lp.coeFn_add p.snd q.snd)).mpr
      (has_weak_gradient_on_add hp hq)

/-- Every real scalar multiple of an L² graph pair satisfies the weak relation. -/
theorem has_weak_gradient_on_lp_pair_smul (c : ℝ)
    (hp : has_weak_gradient_on Ω p.fst p.snd) :
    has_weak_gradient_on Ω (c • p).fst (c • p).snd := by
  rw [WithLp.smul_fst, WithLp.smul_snd]
  have hf : (c • p.fst : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (fun x => c * p.fst x) := by
    filter_upwards [Lp.coeFn_smul c p.fst] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  exact (has_weak_gradient_on_congr_ae hf (Lp.coeFn_smul c p.snd)).mpr
    (has_weak_gradient_on_smul c hp)

/-- The squared WithLp 2 norm of every scalar/vector L² pair is the sum of
the scalar-square and vector-norm-square restricted integrals. -/
theorem norm_sq_lp_pair_eq_integrals
    (p : WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    ‖p‖ ^ 2 = (∫ x, (p.fst x) ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
      ∫ x, ‖p.snd x‖ ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  calc
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
    _ = inner ℝ p.fst p.fst + inner ℝ p.snd p.snd := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    _ = (∫ x, (p.fst x) ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, ‖p.snd x‖ ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [L2.inner_def, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- On the literal weak-gradient graph, the scalar L² component determines
the entire pair. This does not assert that its range is closed in scalar L². -/
theorem injective_fst_weak_gradient_lp_pair :
    Function.Injective
      (fun p : {p : WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) //
          has_weak_gradient_on Ω p.fst p.snd} => p.val.fst) := by
  intro p q hpq
  change p.val.fst = q.val.fst at hpq
  have hq : has_weak_gradient_on Ω p.val.fst q.val.snd := by
    rw [hpq]
    exact q.property
  have hsnd : p.val.snd = q.val.snd :=
    lp_eq_of_has_weak_gradient_on p.val.fst p.property hq
  apply Subtype.ext
  exact (WithLp.ofLp_injective 2) (Prod.ext hpq hsnd)

end PaperFormalization.Internal
