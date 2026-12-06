module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PaperFormalization.Internal.HausdorffLipschitz
public import PaperFormalization.Internal.Section5UHContactChart

/-! # DATUM: a.e. identification on a graph face is pointwise (Theorems 1.1 / 1.5)

On the face `Γ = {a + Qᵀ(t, k t)}` the projection `x ↦ (Q (x - a)).fst` is `1`-Lipschitz and inverts the
parametrisation, so `H^{n-1}(face(V)) ≥ |V| > 0` for every nonempty open `V`. Hence two functions of `t`
that are continuous on `ball 0 R₀` and agree `H^{n-1}`-a.e. on every compact piece of the face agree everywhere. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- The chart projection is `1`-Lipschitz. -/
theorem section5_main_datum_proj_lipschitz
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (Q (x - a)).fst (Q (y - a)).fst
      = ‖section5CFst Q (x - a) - section5CFst Q (y - a)‖ := by rw [dist_eq_norm]; rfl
    _ = ‖section5CFst Q (x - y)‖ := by rw [← map_sub, sub_sub_sub_cancel_right]
    _ ≤ ‖x - y‖ := by
        rw [section5CFst_apply]
        have h1 := WithLp.norm_fst_le (x := Q (x - y))
        rwa [LinearIsometryEquiv.norm_map] at h1
    _ = ((1 : NNReal) : ℝ) * dist x y := by rw [NNReal.coe_one, one_mul, dist_eq_norm]

/-- A.e. agreement on the compact pieces of a graph face gives pointwise agreement. -/
theorem section5_main_datum_eq_of_ae
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) {R₀ : ℝ} {k g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Metric.ball 0 R₀))
    (hv : ContinuousOn (fun t => v (a + Q.symm (WithLp.toLp 2 (t, k t)))) (Metric.ball 0 R₀))
    (hae : ∀ ρ : ℝ, ρ < R₀ →
      ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((fun t => a + Q.symm (WithLp.toLp 2 (t, k t))) '' Metric.closedBall 0 ρ)),
        g (Q (x - a)).fst = v x) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      g t = v (a + Q.symm (WithLp.toLp 2 (t, k t))) := by
  intro t₀ ht₀
  by_contra hne
  have hπ : ∀ t, (Q (a + Q.symm (WithLp.toLp 2 (t, k t)) - a)).fst = t := fun t => by
    simp
  have hcont : ContinuousAt (fun t => g t - v (a + Q.symm (WithLp.toLp 2 (t, k t)))) t₀ :=
    (hg.sub hv).continuousAt (Metric.isOpen_ball.mem_nhds ht₀)
  have hopen := hcont.eventually_ne (sub_ne_zero.2 hne)
  have hδex := Metric.eventually_nhds_iff_ball.1 hopen
  obtain ⟨δ, hδ, hball⟩ := hδex
  have ht₀' : ‖t₀‖ < R₀ := by simpa using ht₀
  set ρ : ℝ := (‖t₀‖ + R₀) / 2 with hρ
  set δ' : ℝ := min δ ((R₀ - ‖t₀‖) / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by linarith)
  have hsub : Metric.ball t₀ δ' ⊆ Metric.closedBall 0 ρ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖t - t₀‖ < δ' := by rwa [← dist_eq_norm]
    have h2 : ‖t‖ ≤ ‖t - t₀‖ + ‖t₀‖ := by
      calc ‖t‖ = ‖(t - t₀) + t₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖t - t₀‖ + ‖t₀‖ := norm_add_le _ _
    have h3 : δ' ≤ (R₀ - ‖t₀‖) / 2 := min_le_right _ _
    linarith
  set Φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun t => a + Q.symm (WithLp.toLp 2 (t, k t)) with hΦ
  set μH : Measure (EuclideanSpace ℝ (Fin n)) := Measure.euclideanHausdorffMeasure (n - 1) with hμH
  have hae' := hae ρ (by linarith)
  rw [ae_iff] at hae'
  have hS : μH (Φ '' Metric.ball t₀ δ') = 0 := by
    have hsubset : Φ '' Metric.ball t₀ δ' ⊆ {x | ¬g (Q (x - a)).fst = v x} := by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hball t (Metric.ball_subset_ball (min_le_left _ _) ht)
      change ¬g (Q (Φ t - a)).fst = v (Φ t)
      rw [hπ t]
      exact fun h => h1 (by rw [h, sub_self])
    have hinter : Φ '' Metric.ball t₀ δ' ∩ Φ '' Metric.closedBall 0 ρ = Φ '' Metric.ball t₀ δ' :=
      Set.inter_eq_left.2 (Set.image_mono hsub)
    have h1 := Measure.le_restrict_apply (μ := μH) (Φ '' Metric.closedBall 0 ρ) (Φ '' Metric.ball t₀ δ')
    rw [hinter] at h1
    exact nonpos_iff_eq_zero.1 (h1.trans ((measure_mono hsubset).trans hae'.le))
  have himg : (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) '' (Φ '' Metric.ball t₀ δ') =
      Metric.ball t₀ δ' := by
    rw [Set.image_image]
    simp only [hΦ, hπ, Set.image_id']
  have hle := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (n - 1)
    ((section5_main_datum_proj_lipschitz Q a).lipschitzOnWith (s := Φ '' Metric.ball t₀ δ'))
  rw [himg, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ENNReal.coe_one, one_pow, one_mul] at hle
  have hpos := Metric.measure_ball_pos volume t₀ hδ'pos
  rw [← hμH, hS] at hle
  exact absurd hle (not_le.2 hpos)

end PaperFormalization.Internal

end
