module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Internal.Section5WeightedBoundsAE
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Weighted Section 5 data in the GT 8.22 Lebesgue classes

For `d ≥ 1`, `σ > 0`, `0 ≤ s ≤ 1/2` and fixed `ε > 0`, finite weighted norms
`‖F‖_{σ,s} < ∞` and `‖G‖_{σ-1,s} < ∞` on `B_R` give the a.e. bounds
`|F(t)| ≤ M_F |t|^σ (ε+|t|²)^{1-s}` and `|G(t)| ≤ M_G |t|^{σ-1} (ε+|t|²)^{1-s}` on `B_R`
(the origin is null). Hence `F` is essentially bounded, so `F ∈ L^p(B_R)` for every `p`,
and `|G|^d ≤ C |t|^{-d(1-σ)}` with `d(1-σ) < d`, so `G ∈ L^d(B_R)` by radial
integrability. With `q = 2d` this is the A33 target `weighted_data_gt822_exponents_statement`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Section5
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- In positive dimension the origin is null, so puncturing the ball does not change the measure. -/
theorem section5_a03_gt822_restrict_ball_punctured {d : ℕ} (hd : 1 ≤ d) (R : ℝ) :
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0}) =
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton _))

/-- A finite weighted norm gives an a.e. pointwise bound on the whole ball. -/
theorem section5_a03_gt822_weighted_ae_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {σ s R : ℝ} {V : Type} [SeminormedAddCommGroup V] {F : EuclideanSpace ℝ (Fin d) → V}
    (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 R)))
    (hfin : Section5.section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      ‖F t‖ ≤ K * (‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s)) := by
  refine ⟨(Section5.section5WeightedNorm ε hε σ s (Metric.ball 0 R) F).toReal,
    ENNReal.toReal_nonneg, ?_⟩
  rw [← section5_a03_gt822_restrict_ball_punctured hd R]
  refine (section5_weighted_ae_bound d ε hε σ s _ (Metric.ball 0 R) V F ENNReal.toReal_nonneg
    (by rw [section5_a03_gt822_restrict_ball_punctured hd R]; exact hF)).mp ?_
  rw [ENNReal.ofReal_toReal hfin.ne]

/-- Monotonicity of the two weight factors on the ball. -/
theorem section5_a03_gt822_weight_le {d : ℕ} {ε σ s R : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hs : s ≤ 1 / 2) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    (ε + ‖t‖ ^ 2) ^ (1 - s) ≤ (ε + R ^ 2) ^ (1 - s) ∧ ‖t‖ ^ σ ≤ R ^ σ := by
  have htR : ‖t‖ < R := mem_ball_zero_iff.mp ht
  have hn := norm_nonneg t
  refine ⟨Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith),
    Real.rpow_le_rpow hn htR.le hσ⟩

/-- A finite `σ`-weighted norm (`σ > 0`) makes a function essentially bounded on the ball. -/
theorem section5_a03_gt822_memLp_flux {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {σ s R : ℝ} (hσ : 0 < σ) (hs : s ≤ 1 / 2) {V : Type} [NormedAddCommGroup V]
    {F : EuclideanSpace ℝ (Fin d) → V}
    (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 R)))
    (hfin : Section5.section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < ⊤) (p : ℝ≥0∞) :
    MemLp F p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  obtain ⟨K, hK, hb⟩ := section5_a03_gt822_weighted_ae_bound hd hε hF hfin
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound hF (K * (R ^ σ * (ε + R ^ 2) ^ (1 - s))) ?_
  filter_upwards [hb, ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht htb
  obtain ⟨h1, h2⟩ := section5_a03_gt822_weight_le (σ := σ) hε hσ.le hs htb
  have hRσ : 0 ≤ R ^ σ :=
    Real.rpow_nonneg ((norm_nonneg t).trans (mem_ball_zero_iff.mp htb).le) _
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h2 h1 (Real.rpow_nonneg (by positivity) _) hRσ) hK)

/-- A finite `(σ - 1)`-weighted norm (`σ > 0`) puts a function in `L^d` of the ball. -/
theorem section5_a03_gt822_memLp_forcing {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {σ s R : ℝ} (hσ : 0 < σ) (hs : s ≤ 1 / 2) {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Metric.ball 0 R)))
    (hfin : Section5.section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G < ⊤) :
    MemLp G (ENNReal.ofReal d) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  obtain ⟨K, hK, hb⟩ := section5_a03_gt822_weighted_ae_bound hd hε hG hfin
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← integrable_norm_rpow_iff hG (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hd0)
    ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd0.le]
  set K' : ℝ := K * (ε + R ^ 2) ^ (1 - s) with hK'
  have hK'0 : 0 ≤ K' := mul_nonneg hK (by positivity)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball 0 R).indicator fun t => ‖G t‖ ^ (d : ℝ)
  have hfin' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  have hmeas : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (hG.norm.aemeasurable.pow_const (d : ℝ)).aestronglyMeasurable
  have hα : (d : ℝ) * (1 - σ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; nlinarith
  have hdecay : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      ‖f t‖ ≤ K' ^ (d : ℝ) * ‖t‖ ^ (-((d : ℝ) * (1 - σ))) := by
    filter_upwards [hb, ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht htb
    obtain ⟨h1, -⟩ := section5_a03_gt822_weight_le (σ := σ) hε hσ.le hs htb
    have hn := norm_nonneg t
    have hGt : ‖G t‖ ≤ K' * ‖t‖ ^ (σ - 1) :=
      calc ‖G t‖ ≤ K * (‖t‖ ^ (σ - 1) * (ε + ‖t‖ ^ 2) ^ (1 - s)) := ht
        _ ≤ K * (‖t‖ ^ (σ - 1) * (ε + R ^ 2) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hK
        _ = K' * ‖t‖ ^ (σ - 1) := by rw [hK']; ring
    have hf : f t = ‖G t‖ ^ (d : ℝ) := Set.indicator_of_mem htb _
    rw [hf, Real.norm_of_nonneg (by positivity)]
    calc ‖G t‖ ^ (d : ℝ) ≤ (K' * ‖t‖ ^ (σ - 1)) ^ (d : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hGt hd0.le
      _ = K' ^ (d : ℝ) * ‖t‖ ^ (-((d : ℝ) * (1 - σ))) := by
          rw [Real.mul_rpow hK'0 (by positivity), ← Real.rpow_mul hn]
          congr 2
          ring
  have hint := integrableOn_ball_of_norm_le_rpow hfin' hα hdecay hmeas
  exact hint.congr_fun (fun t ht => Set.indicator_of_mem ht _) Metric.isOpen_ball.measurableSet



/-- A33 `weighted_data_gt822_exponents_statement`: with `q = 2d`, `F ∈ L^{2d}(B_R)` and
`G ∈ L^d(B_R)`. -/
theorem section5_weighted_data_gt822_exponents :
    ∀ (d : ℕ), 2 ≤ d → ∀ (R ε γ σ s : ℝ), 0 < R →
    ∀ (hε : 0 < ε) (hγ : 0 < γ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (u : ↥(Sobolev.h1_subspace B)) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (G : EuclideanSpace ℝ (Fin d) → ℝ),
      section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G < ⊤ →
      ∃ q : ℝ, (d : ℝ) < q ∧ 2 < q ∧
        MemLp F (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ∧
        MemLp G (ENNReal.ofReal (q / 2)) (volume.restrict (Metric.ball 0 R)) := by
  intro d hd R ε γ σ s hR hε hγ hσ hs hs' B u F G hu hF hG
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * d, by linarith, by linarith, ?_, ?_⟩
  · exact section5_a03_gt822_memLp_flux hd1 hε hσ hs' hu.1.aestronglyMeasurable hF _
  · have h2 : 2 * (d : ℝ) / 2 = d := by ring
    rw [h2]
    exact section5_a03_gt822_memLp_forcing hd1 hε hσ hs' hu.2.1.aestronglyMeasurable hG

end PaperFormalization.Internal

end
