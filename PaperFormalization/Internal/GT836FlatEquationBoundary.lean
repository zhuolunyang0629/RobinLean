module

public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import PaperFormalization.Internal.GT836GraphAreaCoord
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# V04b helpers: the flat boundary piece through the graph area formula

V04c specialised to the chart ball `B(0,4r)` and compact pieces of the flat plane piece of `B(0,s)`;
local finiteness of `𝓗^{n-1}` on `∂W ∩ D = Ψ(T_s)` and local integrability of the flux `q` there (the
hypotheses of V04t), using `Ψ = id + b e_j` on the plane.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

section V04bBoundary

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- V04c on the chart ball `B(0,4r)`, for compact pieces of the flat plane piece of `B(0,s)`. -/
theorem gt836_v04b_graph (j : Fin n) {s r : ℝ} (hsr4 : s ≤ 4 * r) (b : 𝔼 → ℝ)
    (hb : ContDiffOn ℝ 1 b (Metric.ball (0 : 𝔼) (4 * r)))
    (hbP : ∀ x ∈ Metric.ball (0 : 𝔼) (4 * r),
      b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) = b x)
    (S' : Set 𝔼) (hS' : IsCompact S') (hS'T : S' ⊆ {y ∈ Metric.ball (0 : 𝔼) s | y j = 0})
    (F : 𝔼 → ℝ) (hF : ContinuousOn F ((fun y => y + b y • PiLp.single 2 j (1 : ℝ)) '' S')) :
    IntegrableOn F ((fun y => y + b y • PiLp.single 2 j (1 : ℝ)) '' S')
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure 𝔼) ∧
      (∫ x, F x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure 𝔼).restrict
          ((fun y => y + b y • PiLp.single 2 j (1 : ℝ)) '' S')) =
        ∫ y, F (y + b y • PiLp.single 2 j (1 : ℝ)) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure 𝔼).restrict S' := by
  have hPO : ∀ x ∈ ((⟨Metric.ball (0 : 𝔼) (4 * r), Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens 𝔼) : Set 𝔼),
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : 𝔼) ∈
        ((⟨Metric.ball (0 : 𝔼) (4 * r), Metric.isOpen_ball⟩ : TopologicalSpace.Opens 𝔼) : Set 𝔼) ∧
      b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) = b x := by
    intro x hx
    refine ⟨?_, hbP x hx⟩
    have hPx : (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : 𝔼) =
        gt836_normalProjection n j x := by
      ext i
      rw [gt836_normalProjection_apply]
    have hx' : x ∈ Metric.ball (0 : 𝔼) (4 * r) := hx
    show (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : 𝔼) ∈ Metric.ball (0 : 𝔼) (4 * r)
    rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
    rw [hPx]
    exact (gt836_normalProjection_norm_le n j x).trans_lt hx'
  exact gt836_graph_area_coord n j ⟨Metric.ball (0 : 𝔼) (4 * r), Metric.isOpen_ball⟩ b hb hPO
    S' hS' (fun y hy => Metric.ball_subset_ball hsr4 (hS'T hy).1) (fun y hy => (hS'T hy).2) F hF

/-- Local finiteness of the boundary measure on `∂W ∩ D` and local integrability of the flux. -/
theorem gt836_v04b_local_finite (j : Fin n) {s r : ℝ} (hsr4 : s ≤ 4 * r) {W D : Set 𝔼}
    (b : 𝔼 → ℝ) (hb : ContDiffOn ℝ 1 b (Metric.ball (0 : 𝔼) (4 * r)))
    (hbP : ∀ x ∈ Metric.ball (0 : 𝔼) (4 * r),
      b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) = b x)
    {Ψ χ : 𝔼 → 𝔼} (hχc : ContinuousOn χ D) (hχb : ∀ x ∈ D, χ x ∈ Metric.ball (0 : 𝔼) s)
    (hΨχ : ∀ x ∈ D, Ψ (χ x) = x) (hfr : ∀ x ∈ D, x ∈ frontier W ↔ χ x j = 0)
    (hjet : ∀ y ∈ Metric.ball (0 : 𝔼) s, y j = 0 → Ψ y = y + b y • PiLp.single 2 j (1 : ℝ))
    {q : 𝔼 → ℝ} (hq : ContinuousOn q (frontier W ∩ D)) :
    ∀ K : Set 𝔼, IsCompact K → K ⊆ D →
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure 𝔼).restrict (frontier W) K < ⊤ ∧
      IntegrableOn q K ((Measure.euclideanHausdorffMeasure (n - 1) : Measure 𝔼).restrict
        (frontier W)) := by
  intro K hK hKD'
  have hKf : IsCompact (K ∩ frontier W) := hK.inter_right isClosed_frontier
  have hSKc : IsCompact (χ '' (K ∩ frontier W)) :=
    hKf.image_of_continuousOn (hχc.mono (Set.inter_subset_left.trans hKD'))
  have hSKT : χ '' (K ∩ frontier W) ⊆ {y ∈ Metric.ball (0 : 𝔼) s | y j = 0} := by
    rintro _ ⟨x, ⟨hxK, hxf⟩, rfl⟩
    exact ⟨hχb x (hKD' hxK), (hfr x (hKD' hxK)).1 hxf⟩
  have himg : (fun y => y + b y • PiLp.single 2 j (1 : ℝ)) '' (χ '' (K ∩ frontier W)) =
      K ∩ frontier W := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxD := hKD' hx.1
      have hjx := (hjet (χ x) (hχb x hxD) ((hfr x hxD).1 hx.2))
      show χ x + b (χ x) • PiLp.single 2 j (1 : ℝ) ∈ K ∩ frontier W
      rw [← hjx, hΨχ x hxD]
      exact hx
    · intro hz
      have hzD := hKD' hz.1
      refine ⟨χ z, ⟨z, hz, rfl⟩, ?_⟩
      have hjx := (hjet (χ z) (hχb z hzD) ((hfr z hzD).1 hz.2))
      show χ z + b (χ z) • PiLp.single 2 j (1 : ℝ) = z
      rw [← hjx, hΨχ z hzD]
  obtain ⟨hint1, -⟩ := gt836_v04b_graph j hsr4 b hb hbP _ hSKc hSKT (fun _ => (1 : ℝ)) continuousOn_const
  obtain ⟨hintq, -⟩ := gt836_v04b_graph j hsr4 b hb hbP _ hSKc hSKT q
    (hq.mono (by rw [himg]; exact fun x hx => ⟨hx.2, hKD' hx.1⟩))
  rw [himg] at hint1 hintq
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_apply hK.isClosed.measurableSet]
    have h := (integrableOn_const_iff (C := (1 : ℝ))).1 hint1
    simpa using h
  · rw [IntegrableOn, Measure.restrict_restrict hK.isClosed.measurableSet]
    exact hintq

end V04bBoundary

end PaperFormalization.Internal

end
