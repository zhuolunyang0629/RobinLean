module

public import PaperFormalization.Frozen.DongLiSmoothTests
public import PaperFormalization.Frozen.DongLiSurface
public import PaperFormalization.Frozen.Section2BoundaryTrace
import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.CompactSmoothCutoff

/-! Ambient smooth tests for the H¹ Neumann identity. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The H¹ boundary-flux identity holds for every ambient smooth Dong–Li test. -/
theorem section2_h02_smooth_tests :
∀ (n : ℕ) (hn : 2 ≤ n) (W : 𝒪 n)
  (hb : Bornology.IsBounded (W : Set (𝔼 n))) (hL : Geometry.has_lipschitz_boundary W)
  (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ),
  MemLp q 2 (dongli_surface n W) →
  (∀ w : ↥(Sobolev.h1_subspace W),
    (∫ x, inner ℝ (u.val.snd x) (w.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
      ∫ x, q x * boundary_trace n hn W hb hL w x ∂dongli_surface n W) →
  ∀ ψ : dongli_smooth_tests n,
    (∫ x in (W : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
      ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n W := by
  intro n hn W hb hL u q _hq hweak ψ
  let K := closure (W : Set (𝔼 n))
  obtain ⟨χ, hχsmooth, hχcompact, _, hχone, _, _⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact hb.isCompact_closure
      (U := ⊤) (Set.subset_univ K)
  let f : 𝔼 n → ℝ := χ * (ψ : 𝔼 n → ℝ)
  have hf : ContDiff ℝ ∞ f := hχsmooth.mul ψ.2
  have hfc : HasCompactSupport f := hχcompact.mul_right
  have heq (x : 𝔼 n) (hx : x ∈ K) : f =ᶠ[𝓝 x] (ψ : 𝔼 n → ℝ) := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change χ y * (ψ : 𝔼 n → ℝ) y = _
    rw [hy, one_mul]
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (𝔼 n)) ℝ ⊤ :=
    ⟨f, hf, hfc, Set.subset_univ _⟩
  exact (exists_linearMap_testFunction_h1_subspace W).elim fun e he => by
    let w := e φ
    have htrace := (boundary_trace_characterization n hn W hb hL
      (boundary_trace n hn W hb hL)).mpr rfl f hf hfc w (he.1 φ).1
    have hleft : (∫ x, inner ℝ (u.val.snd x) (w.val.snd x)
        ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x in (W : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x) := by
      apply integral_congr_ae
      filter_upwards [(he.1 φ).2, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
      rw [hx, real_inner_comm, inner_gradient_left]
      exact congrArg (fun L : 𝔼 n →L[ℝ] ℝ => L (u.val.snd x))
        ((heq x (subset_closure hxW)).fderiv_eq)
    have hright : (∫ x, q x * boundary_trace n hn W hb hL w x ∂dongli_surface n W) =
        ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n W := by
      apply integral_congr_ae
      filter_upwards [htrace, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxW
      rw [hx, (heq x (frontier_subset_closure hxW)).eq_of_nhds]
    exact hleft.symm.trans ((hweak w).trans hright)

end PaperFormalization.Internal

end
