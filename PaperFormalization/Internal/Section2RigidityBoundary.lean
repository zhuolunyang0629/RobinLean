module

public import PaperFormalization.Internal.LipschitzBoundaryPositive
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Connected

/-! # Boundary agreement and propagation of phase constants -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- Continuous representatives that agree surface-almost everywhere agree at every
point of a Lipschitz boundary. -/
theorem eqOn_frontier_of_ae_eq_of_has_lipschitz_boundary
    {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW : Geometry.has_lipschitz_boundary W)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set _))] g) :
    EqOn f g (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro x hx
  by_contra hne
  have hopen : IsOpen {y | f y ≠ g y} := (isClosed_eq hf hg).isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hne
  have hpos := euclideanHausdorffMeasure_frontier_inter_ball_pos hn hW hx hr
  have hAE := ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : frontier (W : Set _) ∩ Metric.ball x r ⊆ frontier (W : Set _)) hfg
  obtain ⟨y, hy, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hAE
  exact hball hy.2 heq

/-- Continuous finite-valued phase representatives propagate zero from the outer
boundary through a connected domain. No Sobolev gluing is involved. -/
theorem phase_representatives_eq_zero_of_finite_image
    {n : ℕ} {Ω U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (houter : (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hU : (U : Set (EuclideanSpace ℝ (Fin n))) = (Ω : Set _) \ closure (V : Set _))
    (hVΩ : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hVU : frontier (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (U : Set _))
    (hΩU : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (U : Set _))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hffinite : (f '' closure (U : Set (EuclideanSpace ℝ (Fin n)))).Finite)
    (hgfinite : (g '' closure (V : Set (EuclideanSpace ℝ (Fin n)))).Finite)
    (hjump : EqOn f g (frontier (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hzero : EqOn f 0 (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    EqOn f 0 (U : Set (EuclideanSpace ℝ (Fin n))) ∧
      EqOn g 0 (V : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let F : EuclideanSpace ℝ (Fin n) → ℝ := (V : Set _).piecewise g f
  have hFcont : ContinuousOn F (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    apply hg.continuousOn.piecewise
    · intro x hx
      exact (hjump hx.2).symm
    · exact hf.continuousOn
  have hnotV {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ (Ω : Set _))
      (hxV : x ∉ (V : Set _)) : x ∈ closure (U : Set _) := by
    by_cases hxclV : x ∈ closure (V : Set _)
    · exact frontier_subset_closure (hVU (by
        rw [V.isOpen.frontier_eq]
        exact ⟨hxclV, hxV⟩))
    · apply subset_closure
      rw [hU]
      exact ⟨hxΩ, hxclV⟩
  let S : Set ℝ := (f '' closure (U : Set _)) ∪ (g '' closure (V : Set _))
  have hS : S.Finite := hffinite.union hgfinite
  have hmaps : MapsTo F (Ω : Set (EuclideanSpace ℝ (Fin n))) S := by
    intro x hxΩ
    by_cases hxV : x ∈ (V : Set _)
    · right
      exact ⟨x, subset_closure hxV, by simp only [F, piecewise_eq_of_mem _ _ _ hxV]⟩
    · left
      exact ⟨x, hnotV hxΩ hxV, by simp only [F, piecewise_eq_of_notMem _ _ _ hxV]⟩
  obtain ⟨b, hb⟩ := hΩ.nonempty
  have hconst : EqOn F (fun _ => F b) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    exact hΩ.isPreconnected.constant_of_mapsTo hS.isDiscrete hFcont hmaps hx hb
  have hfconst : EqOn f (fun _ => F b) (U : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    have hx' : x ∈ (Ω : Set _) \ closure (V : Set _) := hU ▸ hx
    have hxV : x ∉ (V : Set _) := fun hv => hx'.2 (subset_closure hv)
    have heq := hconst hx'.1
    simpa only [F, piecewise_eq_of_notMem _ _ _ hxV] using heq
  have hfclosure := hfconst.closure hf continuous_const
  obtain ⟨z, hz⟩ := houter
  have hbzero : F b = 0 :=
    (hfclosure (frontier_subset_closure (hΩU hz))).symm.trans (hzero hz)
  constructor
  · intro x hx
    exact (hfconst hx).trans hbzero
  · intro x hx
    have heq := hconst (hVΩ hx)
    simpa only [F, piecewise_eq_of_mem _ _ _ hx, hbzero, Pi.zero_apply] using heq

end PaperFormalization.Internal

end
