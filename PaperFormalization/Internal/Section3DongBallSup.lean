module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Basic

/-! # Pointwise sup and Hölder quotients in `ℝ≥0∞`

Helper for Dong on balls: bounds for the `⨆`-forms of the sup and (partial) Hölder seminorms
used by the Dong proposition, in both directions. -/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal

namespace PaperFormalization.Internal

section SupBounds

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]

omit [MetricSpace X] in
theorem section3_dong_ball_pointSup_le {S : Set X} {f : X → F} {M : ℝ}
    (h : ∀ x ∈ S, ‖f x‖ ≤ M) : (⨆ x : S, ENNReal.ofReal ‖f x‖) ≤ ENNReal.ofReal M :=
  iSup_le fun x => ENNReal.ofReal_le_ofReal (h x x.2)

theorem section3_dong_ball_partialHolder_le (β : NNReal) {S : Set X} (z : X → ℝ) {f : X → F}
    {M : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → z x = z y → ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ)) :
    (⨆ x : S, ⨆ y : S, ⨆ (_ : x ≠ y), ⨆ (_ : z x = z y),
      ENNReal.ofReal (‖f x - f y‖ / dist (x : X) (y : X) ^ (β : ℝ))) ≤ ENNReal.ofReal M := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => iSup_le fun hz => ?_
  have hne : (x : X) ≠ y := fun h' => hxy (Subtype.ext h')
  have hpos : 0 < dist (x : X) (y : X) ^ (β : ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr hne) _
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr (h x x.2 y y.2 hne hz))

omit [MetricSpace X] in
theorem section3_dong_ball_le_of_pointSup_le {S : Set X} {f : X → F} {M : ℝ}
    (h : (⨆ x : S, ENNReal.ofReal ‖f x‖) ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    ∀ x ∈ S, ‖f x‖ ≤ M := by
  intro x hx
  have h1 : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal M :=
    (le_iSup (fun x : S => ENNReal.ofReal ‖f x‖) ⟨x, hx⟩).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

theorem section3_dong_ball_le_of_holder_le (β : NNReal) {S : Set X} {f : X → F} {M : ℝ}
    (h : (⨆ x : S, ⨆ y : S, ⨆ (_ : x ≠ y),
      ENNReal.ofReal (‖f x - f y‖ / dist (x : X) (y : X) ^ (β : ℝ))) ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) (hβ : 0 < β) :
    ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ) := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow (NNReal.coe_ne_zero.mpr hβ.ne')]
  have hne : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h' => hxy (congrArg Subtype.val h')
  have h1 : ENNReal.ofReal (‖f x - f y‖ / dist x y ^ (β : ℝ)) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ h
    refine le_trans ?_ (le_iSup _ (⟨x, hx⟩ : S))
    refine le_trans ?_ (le_iSup _ (⟨y, hy⟩ : S))
    exact le_iSup (fun _ : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ =>
      ENNReal.ofReal (‖f x - f y‖ / dist x y ^ (β : ℝ))) hne
  have hpos : 0 < dist x y ^ (β : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_ofReal_iff hM).mp h1)

end SupBounds

end PaperFormalization.Internal

end
