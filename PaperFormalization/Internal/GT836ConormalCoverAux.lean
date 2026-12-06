module

public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Local conormal estimate: input-free helpers for the coordinate boundary patch

Chart shrinking (`gt836_v10_chart_shrink`), essential sup through a chart
(`gt836_v10_eLpNorm_top_comp_le`), the `C^β` format from pointwise bounds (`gt836_v10_c0_le_of_pointwise`),
Hölder bound of a product (`gt836_v10_holder_mul`) and graph points on the frontier of a coordinate
epigraph (`gt836_v10_graph_mem_frontier`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- Shrinking a chart `Ψ : B(0, s) → D` to `B(0, s′)`: the new image `D′ = D ∩ χ⁻¹(B(0, s′))` is open,
`Ψ` is a bijection `B(0, s′) → D′`, and `D′ ⊆ B(0, ρ)` once `L s′ ≤ ρ` (`Ψ 0 = 0`, `Lip Ψ ≤ L`). -/
theorem gt836_v10_chart_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s s' L ρ : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hL : 0 < L) (hLs : L * s' ≤ ρ)
    {D : Set E} (hD : IsOpen D) {Ψ χ : E → E} (hbij : Set.BijOn Ψ (Metric.ball 0 s) D)
    (hχΨ : ∀ y ∈ Metric.ball 0 s, χ (Ψ y) = y) (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    (hχc : ContinuousOn χ D) (hΨL : LipschitzOnWith (Real.toNNReal L) Ψ (Metric.ball 0 s))
    (hΨ0 : Ψ 0 = 0) :
    IsOpen (D ∩ χ ⁻¹' Metric.ball 0 s') ∧ D ∩ χ ⁻¹' Metric.ball 0 s' ⊆ D ∧
      Set.BijOn Ψ (Metric.ball 0 s') (D ∩ χ ⁻¹' Metric.ball 0 s') ∧
      D ∩ χ ⁻¹' Metric.ball 0 s' ⊆ Metric.ball 0 ρ := by
  have hsub : Metric.ball (0 : E) s' ⊆ Metric.ball 0 s := Metric.ball_subset_ball hss
  refine ⟨hχc.isOpen_inter_preimage hD Metric.isOpen_ball, Set.inter_subset_left,
    ⟨fun y hy => ⟨hbij.mapsTo (hsub hy), ?_⟩, hbij.injOn.mono hsub,
      fun x hx => ⟨χ x, hx.2, hΨχ x hx.1⟩⟩, ?_⟩
  · show χ (Ψ y) ∈ Metric.ball 0 s'
    rw [hχΨ y (hsub hy)]
    exact hy
  · intro x hx
    have hy : χ x ∈ Metric.ball (0 : E) s := hsub hx.2
    have h := hΨL.dist_le_mul (χ x) hy 0 (Metric.mem_ball_self (lt_of_lt_of_le hs' hss))
    rw [hΨχ x hx.1, hΨ0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hL.le] at h
    have h2 : ‖χ x‖ < s' := by simpa using hx.2
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖x‖ ≤ L * ‖χ x‖ := h
      _ < L * s' := mul_lt_mul_of_pos_left h2 hL
      _ ≤ ρ := hLs

/-- Essential sup through a chart: if `Ψ` maps `H` into `T` with a left inverse `χ` differentiable on
`Ψ '' H` (so `Ψ`-preimages of null sets are null on `H`), then `‖u ∘ Ψ‖_{L∞(H)} ≤ ‖u‖_{L∞(T)}`. -/
theorem gt836_v10_eLpNorm_top_comp_le {n : ℕ} {H T : Set (EuclideanSpace ℝ (Fin n))}
    (hHm : MeasurableSet H) (hTm : MeasurableSet T)
    {Ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hmaps : Set.MapsTo Ψ H T) (hχΨ : ∀ y ∈ H, χ (Ψ y) = y) (hχd : DifferentiableOn ℝ χ (Ψ '' H))
    (hm : AEStronglyMeasurable (fun y => u (Ψ y)) (volume.restrict H)) :
    eLpNorm (fun y => u (Ψ y)) ∞ (volume.restrict H) ≤ eLpNorm u ∞ (volume.restrict T) := by
  rw [eLpNorm_exponent_top hm]
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  refine essSup_le_of_ae_le _ ?_
  have hT := ae_le_eLpNormEssSup (f := u) (μ := volume.restrict T)
  rw [ae_iff, Measure.restrict_apply' hTm] at hT
  rw [EventuallyLE, ae_iff, Measure.restrict_apply' hHm]
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hχd.mono (Set.inter_subset_right : {x | ¬‖u x‖ₑ ≤ eLpNormEssSup u (volume.restrict T)} ∩ T ∩
      Ψ '' H ⊆ Ψ '' H)) (measure_mono_null Set.inter_subset_left hT)
  refine measure_mono_null ?_ hnull
  rintro y ⟨hy, hyH⟩
  exact ⟨Ψ y, ⟨⟨hy, hmaps hyH⟩, ⟨y, hyH, rfl⟩⟩, hχΨ y hyH⟩

/-- Real pointwise bounds give the `C^β` format (sup + `eHolderNorm` on the subtype) used by the conormal chart and the flat conormal estimate. -/
theorem gt836_v10_c0_le_of_pointwise {n : ℕ} (β : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hsup : ∀ x ∈ S, |f x| ≤ A)
    (hhol : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ H * dist x y ^ (β : ℝ)) :
    (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm β (fun x : S => f x) ≤
      ENNReal.ofReal (A + H) := by
  rw [ENNReal.ofReal_add hA hH]
  refine add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hsup x.1 x.2)) ?_
  refine (section3HolderSeminorm_le_iff_all_pairs β S f H hH).2 ?_
  intro x y
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (H * dist x y ^ (β : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by
          rw [Real.dist_eq, Subtype.dist_eq]
          exact hhol x.1 x.2 y.1 y.2)
    _ = ENNReal.ofReal H * ENNReal.ofReal (dist x y) ^ (β : ℝ) := by
        rw [ENNReal.ofReal_mul hH, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β)]

/-- Hölder bound of a product from sup and Hölder bounds of the factors. -/
theorem gt836_v10_holder_mul {X : Type*} [PseudoMetricSpace X] {S : Set X} {f g : X → ℝ}
    {A B Hf Hg β : ℝ} (hA : ∀ x ∈ S, |f x| ≤ A) (hB : ∀ x ∈ S, |g x| ≤ B)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ Hf * dist x y ^ β)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ Hg * dist x y ^ β) :
    ∀ x ∈ S, ∀ y ∈ S, |f x * g x - f y * g y| ≤ (A * Hg + B * Hf) * dist x y ^ β := by
  intro x hx y hy
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  calc |f x * (g x - g y) + g y * (f x - f y)|
        ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * (Hg * dist x y ^ β) + B * (Hf * dist x y ^ β) :=
          add_le_add
            (mul_le_mul (hA x hx) (hg x hx y hy) (abs_nonneg _) ((abs_nonneg _).trans (hA x hx)))
            (mul_le_mul (hB y hy) (hf x hx y hy) (abs_nonneg _) ((abs_nonneg _).trans (hB y hy)))
    _ = (A * Hg + B * Hf) * dist x y ^ β := by ring


/-- In a coordinate epigraph (`x ∈ W ↔ b (P x) < x j` on `B(0, R)`), graph points of `B(0, R)` lie on `∂W`. -/
theorem gt836_v10_graph_mem_frontier {n : ℕ} (j : Fin n) {R : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      x ∈ W ↔ b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) < x j)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R)
    (hxg : x j = b (WithLp.toLp 2 (fun i => if i = j then 0 else x i))) :
    x ∈ frontier W := by
  have hxW : x ∉ W := fun h => by have := (hiff x hx).1 h; linarith
  show x ∈ closure W ∧ x ∉ interior W
  refine ⟨?_, by rwa [hW.interior_eq]⟩
  set e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ) with he
  have hPe : ∀ δ : ℝ, (WithLp.toLp 2 (fun i => if i = j then 0 else (x + δ • e) i) :
      EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (fun i => if i = j then 0 else x i) := by
    intro δ
    congr 1
    funext i
    by_cases hi : i = j
    · simp [hi]
    · simp [hi, he]
  have hje : ∀ δ : ℝ, (x + δ • e) j = x j + δ := by
    intro δ
    simp [he]
  have hne : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hR : 0 < R - ‖x‖ := by rw [mem_ball_zero_iff] at hx; linarith
  have hδ : 0 < min (ε / 2) ((R - ‖x‖) / 2) := lt_min (by linarith) (by linarith)
  have h1 := min_le_left (ε / 2) ((R - ‖x‖) / 2)
  have h2 := min_le_right (ε / 2) ((R - ‖x‖) / 2)
  have hsm : ‖min (ε / 2) ((R - ‖x‖) / 2) • e‖ = min (ε / 2) ((R - ‖x‖) / 2) := by
    rw [norm_smul, hne, mul_one, Real.norm_of_nonneg hδ.le]
  refine ⟨x + min (ε / 2) ((R - ‖x‖) / 2) • e, ?_, ?_⟩
  · have hmem : x + min (ε / 2) ((R - ‖x‖) / 2) • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff]
      linarith [norm_add_le x (min (ε / 2) ((R - ‖x‖) / 2) • e)]
    rw [hiff _ hmem, hPe, hje]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hsm]
    linarith

end PaperFormalization.Internal

end
