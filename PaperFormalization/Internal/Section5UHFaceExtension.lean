module

public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # Face step of Lemma 5.5: extension by one-sided limits

`section5_uh_face_ext U v` is `v` on `U` and the limit of `v` along `𝓝[U] x` elsewhere. If `v` is continuous
and bounded by `K₀` on the open set `U`, Cauchy at every point of `Γ` (a set disjoint from `U`), and pairs of
points of `Γ` at distance `< ρ` are approximated by pairs in `U` whose values differ by at most
`A · dist^β`, then the extension is continuous on `U ∪ Γ` and its `C^β` norm on `Γ` is at most
`K₀ + max A (2 K₀ / ρ^β)`. -/

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open Classical in
/-- `v` on `U`, one-sided limits elsewhere. -/
noncomputable def section5_uh_face_ext {X : Type*} [TopologicalSpace X] (U : Set X) (v : X → ℝ)
    (x : X) : ℝ :=
  if x ∈ U then v x else limUnder (𝓝[U] x) v

variable {X : Type*} [MetricSpace X]

theorem section5_uh_face_ext_of_mem {U : Set X} (v : X → ℝ) {x : X} (hx : x ∈ U) :
    section5_uh_face_ext U v x = v x := by
  simp [section5_uh_face_ext, hx]

/-- At a Cauchy point outside `U` the extension is the limit. -/
theorem section5_uh_face_ext_tendsto {U : Set X} {v : X → ℝ} {x : X} (hxU : x ∉ U)
    (hcl : x ∈ closure U)
    (hc : ∀ ζ > 0, ∃ θ > 0, ∀ y ∈ U, ∀ y' ∈ U, dist y x < θ → dist y' x < θ → |v y - v y'| < ζ) :
    Tendsto v (𝓝[U] x) (𝓝 (section5_uh_face_ext U v x)) := by
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hcau : Cauchy ((𝓝[U] x).map v) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ζ hζ => ?_⟩
    have h := hc ζ hζ
    refine ⟨v '' (U ∩ Metric.ball x h.choose), image_mem_map
      (inter_mem_nhdsWithin U (Metric.ball_mem_nhds x h.choose_spec.1)), ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [Real.dist_eq]
    exact h.choose_spec.2 y hy.1 y' hy'.1 hy.2 hy'.2
  have hlim := tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 hcau)
  have heq : section5_uh_face_ext U v x = limUnder (𝓝[U] x) v := by
    simp [section5_uh_face_ext, hxU]
  rw [heq]
  exact hlim

/-- Pair estimate at limit points. -/
theorem section5_uh_face_ext_pair {U : Set X} {v : X → ℝ} {x x' : X} {M : ℝ}
    (hx : Tendsto v (𝓝[U] x) (𝓝 (section5_uh_face_ext U v x)))
    (hx' : Tendsto v (𝓝[U] x') (𝓝 (section5_uh_face_ext U v x')))
    (happ : ∀ θ > 0, ∃ y ∈ U, ∃ y' ∈ U, dist y x < θ ∧ dist y' x' < θ ∧ |v y - v y'| ≤ M) :
    |section5_uh_face_ext U v x - section5_uh_face_ext U v x'| ≤ M := by
  refine le_of_forall_pos_lt_add fun ζ hζ => ?_
  have h1 := (Metric.tendsto_nhdsWithin_nhds.1 hx) (ζ / 2) (half_pos hζ)
  have h2 := (Metric.tendsto_nhdsWithin_nhds.1 hx') (ζ / 2) (half_pos hζ)
  have h3 := happ (min h1.choose h2.choose) (lt_min h1.choose_spec.1 h2.choose_spec.1)
  have hy := h3.choose_spec
  have hy' := hy.2.choose_spec
  have e1 := h1.choose_spec.2 hy.1 (hy'.2.1.trans_le (min_le_left _ _))
  have e2 := h2.choose_spec.2 hy'.1 (hy'.2.2.1.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at e1 e2
  have t1 := abs_sub_le (section5_uh_face_ext U v x) (v h3.choose) (section5_uh_face_ext U v x')
  have t2 := abs_sub_le (v h3.choose) (v hy.2.choose) (section5_uh_face_ext U v x')
  rw [abs_sub_comm] at e1
  linarith [hy'.2.2.2]

end PaperFormalization.Internal
