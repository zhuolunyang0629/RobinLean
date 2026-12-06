module

public import PaperFormalization.Internal.Section8AffRobin
public import PaperFormalization.Internal.Section5AffineBridgeH1
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 8 (AFFV): the affine local bridge with variable bonding parameters

Subtracting an affine function from a variable local Robin solution on the gap solves the variable
local Robin problem with corrected face data (the constant case with `γ ↦ Γᵢ(t)`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- **AFFV.** Variable-bonding affine local bridge. -/
theorem section8_affine_bridge : A52.s8_affine_bridge_statement := by
  classical
  intro n hn ε R c₁ c₂ γ₀ Λ hε hγ₀ hR hc₁ hc₂ h hgeom a Q W hb hl hW Γ g u hΓ hu A bn b
  refine (⟨_, rfl⟩ : ∃ T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))),
      T = Section2.boundary_trace n hn W hb hl).elim fun T hT => ?_
  refine (section5AffineBridge_affine_h1 hn W hb hl T hT
    (Q.symm (WithLp.toLp 2 (b, bn))) a A).elim fun v₀ hv => ?_
  have hv₁ := hv.1
  have hv₂ := hv.2.1
  have hv₃ := hv.2.2
  refine ⟨u - v₀, fun i t => g i t - A - inner ℝ b t -
    bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
    Γ i t * section5AffineBridgeNormal b bn (fun i => (h i).val) i t, ?_, fun i t _ => rfl, ?_⟩
  · filter_upwards [section5AffineBridge_h1_fst_sub W u v₀, hv₁] with x hx1 hx2
    rw [hx1, hx2, section5AffineBridge_inner_chart Q b bn (x - a)]
    ring
  · refine section8AffRobin_main hn hε hγ₀ hR hc₁ h hgeom a Q W hb hl hW Γ g _ u hΓ A bn b hu
      T hT (fun i t _ => rfl) (u - v₀) ?_ ?_
    · filter_upwards [section5AffineBridge_h1_snd_sub W u v₀, hv₂] with x hx1 hx2
      rw [hx1, hx2]
    · exact section5AffineBridge_trace_sub_affine T u v₀ _ _ hv₃ Filter.EventuallyEq.rfl

end PaperFormalization.Internal

end
