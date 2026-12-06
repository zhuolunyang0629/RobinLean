module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Flat equation helpers: chart-image geometry and the pushed test

For the conormal chart `Ψ : B(0,s) → D` with inverse `χ`: `χ` maps `D` into `B(0,s)`; a point of `D` is in
the physical domain `W` iff its flat preimage is in the upper half, and on `∂W` iff it is on the plane;
the pushed test `1_D · (ψ ∘ χ)` of a `C¹` test `ψ` supported in `B(0,s)` is a `C¹` test supported in
`Ψ(tsupport ψ) ⊆ D` with the chain-rule derivative; `DΨ(y) ∘ Dχ(Ψ y) = id`.
-/

set_option autoImplicit false

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

section V04bGeometry

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The inverse chart maps the chart image into the flat ball. -/
theorem gt836_v04b_chi_mem_ball {s : ℝ} {D : Set 𝔼} {Ψ χ : 𝔼 → 𝔼}
    (hBij : Set.BijOn Ψ (Metric.ball (0 : 𝔼) s) D)
    (hχΨ : ∀ y ∈ Metric.ball (0 : 𝔼) s, χ (Ψ y) = y)
    {x : 𝔼} (hx : x ∈ D) : χ x ∈ Metric.ball (0 : 𝔼) s := by
  obtain ⟨y, hy, rfl⟩ := hBij.surjOn hx
  rwa [hχΨ y hy]

/-- A chart-image point lies in the physical domain iff its flat preimage is in the upper half. -/
theorem gt836_v04b_mem_iff {j : Fin n} {s r : ℝ} {W D : Set 𝔼} {b : 𝔼 → ℝ} {P Ψ χ : 𝔼 → 𝔼}
    (hW : ∀ x ∈ Metric.ball (0 : 𝔼) (4 * r), x ∈ W ↔ b (P x) < x j)
    (hD : D ⊆ Metric.ball (0 : 𝔼) (4 * r))
    (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    (hside : ∀ y ∈ Metric.ball (0 : 𝔼) s,
      (0 < y j ↔ b (P (Ψ y)) < Ψ y j) ∧ (y j = 0 ↔ Ψ y j = b (P (Ψ y))))
    (hχb : ∀ x ∈ D, χ x ∈ Metric.ball (0 : 𝔼) s)
    {x : 𝔼} (hx : x ∈ D) : x ∈ W ↔ 0 < χ x j := by
  have h := (hside (χ x) (hχb x hx)).1
  rw [hΨχ x hx] at h
  rw [h]
  exact hW x (hD hx)

/-- A chart-image point lies on the frontier of the physical domain iff its flat preimage is on
the plane. -/
theorem gt836_v04b_mem_frontier_iff {j : Fin n} {s : ℝ} {W : Set 𝔼} {D : Set 𝔼} {Ψ χ : 𝔼 → 𝔼}
    (hWo : IsOpen W) (hDo : IsOpen D)
    (hmem : ∀ x ∈ D, x ∈ W ↔ 0 < χ x j)
    (hχc : ContinuousOn χ D) (hΨc : ContinuousOn Ψ (Metric.ball (0 : 𝔼) s))
    (hΨD : Set.MapsTo Ψ (Metric.ball (0 : 𝔼) s) D)
    (hχΨ : ∀ y ∈ Metric.ball (0 : 𝔼) s, χ (Ψ y) = y)
    (hχb : ∀ x ∈ D, χ x ∈ Metric.ball (0 : 𝔼) s)
    (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    {x : 𝔼} (hx : x ∈ D) : x ∈ frontier W ↔ χ x j = 0 := by
  rw [hWo.frontier_eq]
  constructor
  · rintro ⟨hcl, hnW⟩
    rcases lt_trichotomy (χ x j) 0 with h | h | h
    · exfalso
      have hcont : Continuous fun z : 𝔼 => z j := PiLp.continuous_apply 2 _ j
      have hop : IsOpen (D ∩ χ ⁻¹' {z : 𝔼 | z j < 0}) :=
        hχc.isOpen_inter_preimage hDo (isOpen_lt hcont continuous_const)
      obtain ⟨z, ⟨hzD, hz⟩, hzW⟩ := mem_closure_iff.1 hcl _ hop ⟨hx, h⟩
      have h1 := (hmem z hzD).1 hzW
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz
      linarith
    · exact h
    · exact absurd ((hmem x hx).2 h) hnW
  · intro h
    refine ⟨?_, fun hxW => by have := (hmem x hx).1 hxW; linarith⟩
    have hy : χ x ∈ Metric.ball (0 : 𝔼) s := hχb x hx
    have hlim : Tendsto (fun t : ℝ => χ x + t • EuclideanSpace.single j (1 : ℝ))
        (𝓝[>] 0) (𝓝 (χ x)) := by
      have hc : Continuous (fun t : ℝ => χ x + t • EuclideanSpace.single j (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 := hc.tendsto 0
      simp only [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        χ x + t • EuclideanSpace.single j (1 : ℝ) ∈ Metric.ball (0 : 𝔼) s :=
      hlim.eventually (Metric.isOpen_ball.mem_nhds hy)
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hΨt : Tendsto (fun t : ℝ => Ψ (χ x + t • EuclideanSpace.single j (1 : ℝ)))
        (𝓝[>] 0) (𝓝 (Ψ (χ x))) :=
      ((hΨc.continuousAt (Metric.isOpen_ball.mem_nhds hy)).tendsto).comp hlim
    rw [hΨχ x hx] at hΨt
    apply mem_closure_of_tendsto hΨt
    filter_upwards [hball, hpos] with t ht htp
    rw [hmem _ (hΨD ht), hχΨ _ ht]
    simp [h, htp]

/-- Support facts for the pushed test `1_D · (ψ ∘ χ)`. -/
theorem gt836_v04b_push_tsupport {s : ℝ} {D : Set 𝔼} {Ψ χ : 𝔼 → 𝔼}
    (hΨc : ContinuousOn Ψ (Metric.ball (0 : 𝔼) s))
    (hΨD : Set.MapsTo Ψ (Metric.ball (0 : 𝔼) s) D)
    (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    {ψ : 𝔼 → ℝ} (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : 𝔼) s) :
    IsCompact (Ψ '' tsupport ψ) ∧ Ψ '' tsupport ψ ⊆ D ∧
      tsupport (D.indicator (ψ ∘ χ)) ⊆ Ψ '' tsupport ψ := by
  have hK : IsCompact (Ψ '' tsupport ψ) := hψc.image_of_continuousOn (hΨc.mono hψs)
  refine ⟨hK, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hΨD (hψs hy)
  · apply closure_minimal _ hK.isClosed
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD] at hx
      exact ⟨χ x, subset_tsupport _ hx, hΨχ x hxD⟩
    · exact absurd (Set.indicator_of_notMem hxD _) hx

/-- The pushed test is `C¹`. -/
theorem gt836_v04b_push_contDiff {D : Set 𝔼} {χ : 𝔼 → 𝔼} (hDo : IsOpen D)
    (hχ : ContDiffOn ℝ 1 χ D) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hts : tsupport (D.indicator (ψ ∘ χ)) ⊆ D) :
    ContDiff ℝ 1 (D.indicator (ψ ∘ χ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D
  · have heq : D.indicator (ψ ∘ χ) =ᶠ[𝓝 x] ψ ∘ χ :=
      Filter.eventuallyEq_of_mem (hDo.mem_nhds hx) (fun z hz => Set.indicator_of_mem hz _)
    exact (hψ.contDiffAt.comp x (hχ.contDiffAt (hDo.mem_nhds hx))).congr_of_eventuallyEq heq
  · have hx' : x ∉ tsupport (D.indicator (ψ ∘ χ)) := fun h => hx (hts h)
    have h0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0

/-- Derivative of the pushed test at a chart-image point. -/
theorem gt836_v04b_push_hasFDerivAt {D : Set 𝔼} {χ : 𝔼 → 𝔼} (hDo : IsOpen D)
    (hχ : ContDiffOn ℝ 1 χ D) {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 1 ψ) {x : 𝔼} (hx : x ∈ D) :
    HasFDerivAt (D.indicator (ψ ∘ χ)) ((fderiv ℝ ψ (χ x)).comp (fderiv ℝ χ x)) x := by
  have hχd : DifferentiableAt ℝ χ x :=
    (hχ.contDiffAt (hDo.mem_nhds hx)).differentiableAt one_ne_zero
  have hψd : DifferentiableAt ℝ ψ (χ x) := hψ.differentiable one_ne_zero _
  have heq : D.indicator (ψ ∘ χ) =ᶠ[𝓝 x] ψ ∘ χ :=
    Filter.eventuallyEq_of_mem (hDo.mem_nhds hx) (fun z hz => Set.indicator_of_mem hz _)
  exact (hψd.hasFDerivAt.comp x hχd.hasFDerivAt).congr_of_eventuallyEq heq

/-- `DΨ(y) ∘ Dχ(Ψ y) = id` from `Ψ ∘ χ = id` on the open chart image. -/
theorem gt836_v04b_fderiv_comp_inv {s : ℝ} {D : Set 𝔼} {Ψ χ : 𝔼 → 𝔼} (hDo : IsOpen D)
    (hΨ : ContDiffOn ℝ 1 Ψ (Metric.ball (0 : 𝔼) s)) (hχ : ContDiffOn ℝ 1 χ D)
    (hΨD : Set.MapsTo Ψ (Metric.ball (0 : 𝔼) s) D)
    (hχΨ : ∀ y ∈ Metric.ball (0 : 𝔼) s, χ (Ψ y) = y)
    (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    {y : 𝔼} (hy : y ∈ Metric.ball (0 : 𝔼) s) :
    (fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y)) = ContinuousLinearMap.id ℝ 𝔼 := by
  have hx : Ψ y ∈ D := hΨD hy
  have hΨd : DifferentiableAt ℝ Ψ y :=
    (hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hχd : DifferentiableAt ℝ χ (Ψ y) :=
    (hχ.contDiffAt (hDo.mem_nhds hx)).differentiableAt one_ne_zero
  have hg : HasFDerivAt Ψ (fderiv ℝ Ψ y) (χ (Ψ y)) := by
    rw [hχΨ y hy]
    exact hΨd.hasFDerivAt
  have h1 : HasFDerivAt (Ψ ∘ χ) ((fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y))) (Ψ y) :=
    hg.comp (Ψ y) hχd.hasFDerivAt
  have heq : Ψ ∘ χ =ᶠ[𝓝 (Ψ y)] id :=
    Filter.eventuallyEq_of_mem (hDo.mem_nhds hx) (fun z hz => hΨχ z hz)
  have h2 : HasFDerivAt (Ψ ∘ χ) (ContinuousLinearMap.id ℝ 𝔼) (Ψ y) :=
    (hasFDerivAt_id (Ψ y)).congr_of_eventuallyEq heq
  exact h1.unique h2

end V04bGeometry

end PaperFormalization.Internal

end
