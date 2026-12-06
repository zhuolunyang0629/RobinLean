module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support
import PaperFormalization.Internal.CompactSmoothCutoff
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox

set_option autoImplicit false

public section
open scoped ContDiff Topology
namespace PaperFormalization.Internal

/-- Continuous real data on a compact Euclidean set admit uniform ambient smooth
compactly supported approximation. -/
theorem section2_trace_uniform_smooth_approximation {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContinuousOn v K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x ∈ K, ‖f x - v x‖ ≤ ε := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨fun x : K => v x, continuousOn_iff_continuous_domRestrict.mp hv⟩ : C(K, ℝ))
  have hFeq (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : F x = v x :=
    congrArg (fun G : C(K, ℝ) => G ⟨x, hx⟩) hF
  obtain ⟨g, hg, hclose, _⟩ := F.continuous.exists_contDiff_approx (⊤ : ℕ∞)
    (ε_cont := continuous_const) (fun _ => hε)
  obtain ⟨χ, hχ, hχc, _, hχone, _⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := ⊤) hK (by simp)
  refine ⟨fun x => χ x * g x, hχ.mul hg, hχc.mul_right, ?_⟩
  intro x hx
  have hone : χ x = 1 := (hχone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  change ‖χ x * g x - v x‖ ≤ ε
  rw [hone, one_mul, ← hFeq x hx, ← dist_eq_norm]
  exact (hclose x).le
end PaperFormalization.Internal
