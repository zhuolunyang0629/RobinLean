module

public import PaperFormalization.Frozen.H1Membership
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperFormalization.Internal.WeakGradientBasic

/-!
# H¹ representatives and L² gradient classes

H¹ membership is unchanged by almost-everywhere equality on the domain.
For a scalar L² class, it is equivalent to existence of an L² weak-gradient
class, and this gradient class is unique. No gradient is selected here.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
variable {f f' : EuclideanSpace ℝ (Fin d) → ℝ}

/-- H¹ membership depends only on the representative almost everywhere on the
domain; values outside the domain are unrestricted. -/
theorem mem_h1_on_congr_ae (hf : f =ᵐ[volume.restrict Ω] f') :
    mem_h1_on Ω f ↔ mem_h1_on Ω f' := by
  constructor
  · rintro ⟨hflp, g, hglp, hfg⟩
    exact ⟨(memLp_congr_ae hf).mp hflp, g, hglp,
      (has_weak_gradient_on_congr_ae hf Filter.EventuallyEq.rfl).mp hfg⟩
  · rintro ⟨hflp, g, hglp, hfg⟩
    exact ⟨(memLp_congr_ae hf).mpr hflp, g, hglp,
      (has_weak_gradient_on_congr_ae hf Filter.EventuallyEq.rfl).mpr hfg⟩

/-- A scalar L² class has H¹ representatives exactly when it admits an L²
weak-gradient class. Canonical representatives are related by AE transport. -/
theorem mem_h1_on_iff_exists_lp_weak_gradient
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    mem_h1_on Ω u ↔
      ∃ G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω),
        has_weak_gradient_on Ω u G := by
  constructor
  · rintro ⟨_, g, hglp, hfg⟩
    refine ⟨hglp.toLp g, ?_⟩
    exact (has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl hglp.coeFn_toLp).mpr hfg
  · rintro ⟨G, hG⟩
    exact ⟨Lp.memLp u, G, Lp.memLp G, hG⟩

/-- An ambient representative belongs to H¹ exactly when its AE class occurs
as the scalar component of an L² pair satisfying the actual weak relation. -/
theorem mem_h1_on_iff_exists_lp_pair :
    mem_h1_on Ω f ↔
      ∃ U : Lp ℝ 2 (volume.restrict Ω),
        ∃ G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω),
          (U : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f ∧
            has_weak_gradient_on Ω U G := by
  constructor
  · intro hf
    let U : Lp ℝ 2 (volume.restrict Ω) := hf.1.toLp f
    have hU : mem_h1_on Ω U := (mem_h1_on_congr_ae hf.1.coeFn_toLp).mpr hf
    obtain ⟨G, hG⟩ := (mem_h1_on_iff_exists_lp_weak_gradient U).mp hU
    exact ⟨U, G, hf.1.coeFn_toLp, hG⟩
  · rintro ⟨U, G, hUf, hG⟩
    exact (mem_h1_on_congr_ae hUf).mp
      ((mem_h1_on_iff_exists_lp_weak_gradient U).mpr ⟨G, hG⟩)

/-- Two L² weak-gradient classes of one scalar L² class are equal. -/
theorem lp_eq_of_has_weak_gradient_on
    (u : Lp ℝ 2 (volume.restrict Ω))
    {G G' : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)}
    (hG : has_weak_gradient_on Ω u G) (hG' : has_weak_gradient_on Ω u G') :
    G = G' := by
  exact Lp.ext (ae_eq_of_has_weak_gradient_on hG hG')

end PaperFormalization.Internal
