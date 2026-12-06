module

public import PaperFormalization.Internal.Section7MainStatementsUnit
public import PaperFormalization.Internal.Section7MainDilH1
import PaperFormalization.Internal.GT836TraceChart

/-! # The `H¹`/trace dilation statement: `H¹` and trace transport under the dilation `x ↦ s • x` (`dilation_h1_trace_statement`)

The `H¹` part is `section7_dil_h1_exists` pulled back along `x ↦ s • x`. For the trace, the dilation
`Φ = s •` is a global `C¹` map with derivative bound `s + s⁻¹` and Lipschitz inverse `s⁻¹ •`, mapping
`W` into `W'` and `∂W` onto `∂W'` (homeomorphism); the trace-through-a-chart theorem
`gt836_trace_chart` (itself the uniqueness/`C¹` characterization of the trace) gives
`Tr_W w = (Tr_{W'} w') ∘ Φ` `𝓗^{n-1}`-a.e. on `∂W`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

/-- The inverse dilation `x ↦ s⁻¹ • x` is Lipschitz with constant `s + s⁻¹` (`s > 0`). -/
theorem section7_dil_inv_lipschitzOnWith {d : ℕ} (s : ℝ) (hs : 0 < s)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzOnWith (Real.toNNReal (s + s⁻¹)) (fun x : EuclideanSpace ℝ (Fin d) => s⁻¹ • x) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    Real.coe_toNNReal _ (add_pos hs (inv_pos.mpr hs)).le]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs.le) dist_nonneg

/-- The dilation maps `∂W` into `∂W'` when `W' = s • W`, `s > 0`. -/
theorem section7_dil_mapsTo_frontier {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => s • x) '' W) :
    Set.MapsTo (fun x : EuclideanSpace ℝ (Fin d) => s • x) (frontier W) (frontier W') := by
  intro x hx
  rw [hW', ← (isHomeomorph_smul₀ hs.ne').image_frontier W]
  exact ⟨x, hx, rfl⟩

/-- The `H¹`/trace dilation statement, exactly `dilation_h1_trace_statement`. -/
theorem section7_dilation_h1_trace : dilation_h1_trace_statement := by
  intro n hn s hs W W' hb hl hb' hl' hW' w
  obtain ⟨w', h1, h2⟩ := section7_dil_h1_exists s hs W W' hW' w
  have hfst : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      w'.val.fst (s • x) = w.val.fst x := by
    filter_upwards [section7_dil_ae_pullback s hs _ _ hW' h1] with x hx
    rw [hx, inv_smul_smul₀ hs.ne']
  have hsnd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      w'.val.snd (s • x) = s⁻¹ • w.val.snd x := by
    filter_upwards [section7_dil_ae_pullback s hs _ _ hW' h2] with x hx
    rw [hx, inv_smul_smul₀ hs.ne']
  refine ⟨w', hfst, hsnd, ?_⟩
  have htr := gt836_trace_chart n hn W' W hb' hl' hb hl (fun x => s • x) (fun x => s⁻¹ • x)
    Set.univ (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) (s + s⁻¹) isOpen_univ
    (Set.subset_univ _) (add_pos hs (inv_pos.mpr hs)) (contDiff_id.const_smul s).contDiffOn
    (fun x _ => section5_dilation_norm_fderiv_le n s hs x) (fun x _ => inv_smul_smul₀ hs.ne' x)
    (section7_dil_inv_lipschitzOnWith s hs _)
    (fun x hx => by
      change s • x ∈ (W' : Set (EuclideanSpace ℝ (Fin n)))
      rw [hW']
      exact ⟨x, hx, rfl⟩)
    subset_rfl (section7_dil_mapsTo_frontier s hs _ _ hW') w' w
    (hfst.mono fun x hx => hx.symm)
  filter_upwards [htr] with x hx
  exact hx.symm

end PaperFormalization.Internal

end
