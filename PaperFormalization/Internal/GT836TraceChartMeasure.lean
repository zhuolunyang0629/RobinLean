module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.WeakGradientCompMeasure
public import PaperFormalization.Internal.TraceLocalityRestriction
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # V09a: measure transport under a map with Lipschitz left inverse

The pushforward of restricted Euclidean Hausdorff measure under a map with an `L`-Lipschitz left
inverse is dominated by `L^d` times the restricted measure on the image side. Consequences: `L²`
distance bounds for pullbacks, and identification of `L²` limits of pullbacks. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- Pushforward bound for restricted Euclidean Hausdorff measure under a map with a
Lipschitz left inverse. -/
theorem map_restrict_le {n : ℕ} (d : ℕ)
    {S R : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Φ Φinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : AEMeasurable Φ ((Measure.euclideanHausdorffMeasure d :
      Measure (EuclideanSpace ℝ (Fin n))).restrict S))
    (hmaps : Set.MapsTo Φ S R) (hleft : ∀ x ∈ S, Φinv (Φ x) = x)
    {K : ℝ≥0} (hK : LipschitzOnWith K Φinv (Φ '' S)) :
    Measure.map Φ ((Measure.euclideanHausdorffMeasure d :
      Measure (EuclideanSpace ℝ (Fin n))).restrict S) ≤
      ((K ^ d : ℝ≥0) : ℝ≥0∞) • (Measure.euclideanHausdorffMeasure d :
        Measure (EuclideanSpace ℝ (Fin n))).restrict R := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply_of_aemeasurable hΦ hA, Measure.smul_apply, Measure.restrict_apply hA,
    Measure.restrict_apply' hS]
  have heq : Φ ⁻¹' A ∩ S = Φinv '' (Φ '' S ∩ A) := by
    ext x
    constructor
    · intro hx
      exact ⟨Φ x, ⟨⟨x, hx.2, rfl⟩, hx.1⟩, hleft x hx.2⟩
    · rintro ⟨y, ⟨⟨x, hx, rfl⟩, hyA⟩, rfl⟩
      rw [hleft x hx]
      exact ⟨hyA, hx⟩
  have hsub : Φ '' S ∩ A ⊆ A ∩ R := by
    rintro _ ⟨⟨x, hx, rfl⟩, hA'⟩
    exact ⟨hA', hmaps hx⟩
  have himg := (hK.mono (Set.inter_subset_left : Φ '' S ∩ A ⊆ Φ '' S)).hausdorffMeasure_image_le
    (d := (d : ℝ)) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at himg
  have h2 : μH[(d : ℝ)] (Φinv '' (Φ '' S ∩ A)) ≤ (K : ℝ≥0∞) ^ d * μH[(d : ℝ)] (A ∩ R) :=
    himg.trans (mul_le_mul_right (measure_mono hsub) _)
  rw [heq, Measure.euclideanHausdorffMeasure_def, Measure.coe_nnreal_smul_apply,
    Measure.coe_nnreal_smul_apply, smul_eq_mul, ENNReal.coe_pow]
  calc _ ≤ _ := mul_le_mul_right h2 _
    _ = _ := by ring

/-- `L²` distance of two pullbacks. -/
theorem dist_le_of_comp {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {ν : Measure β} {Φ : α → β}
    (hΦ : AEMeasurable Φ μ) {C : ℝ≥0} (hmap : Measure.map Φ μ ≤ (C : ℝ≥0∞) • ν)
    {L : ℝ} (hL : 0 ≤ L) (A B : Lp F 2 μ) (a b : Lp F 2 ν)
    (hAB : ∀ᵐ x ∂μ, ‖A x - B x‖ ≤ L * ‖a (Φ x) - b (Φ x)‖) :
    dist A B ≤ L * (((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist a b) := by
  have hac : Measure.map Φ μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hmap
  have hsub : (⇑(a - b) ∘ Φ) =ᵐ[μ] fun x => a (Φ x) - b (Φ x) :=
    ae_eq_comp' hΦ (Lp.coeFn_sub a b) hac
  have hcomp : MemLp (⇑(a - b) ∘ Φ) 2 μ := memLp_two_comp_of_map_le hΦ hmap (Lp.memLp (a - b))
  have hbound : ∀ᵐ x ∂μ, ‖(A - B : Lp F 2 μ) x‖ ≤ L * ‖(⇑(a - b) ∘ Φ) x‖ := by
    filter_upwards [Lp.coeFn_sub A B, hsub, hAB] with x h1 h2 h3
    rw [h1, h2]
    exact h3
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable (A - B)) hbound 2
  have hn := lpNorm_two_comp_le_of_map_le hΦ hmap (Lp.memLp (a - b))
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (⇑(A - B)) 2 μ).toReal ≤ (ENNReal.ofReal L * eLpNorm (⇑(a - b) ∘ Φ) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcomp.eLpNorm_ne_top) he
    _ = L * (eLpNorm (⇑(a - b) ∘ Φ) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hL

/-- Abstract identification of the limit: `L²` limits on the boundary pieces are compatible with
pulling back by `Φ` when the approximants are. -/
theorem ae_eq_comp_of_tendsto {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ' ν : Measure α} {σ : Measure β} (hνσ' : ν ≤ σ') {Φ : α → β} (hΦ : AEMeasurable Φ ν)
    {C : ℝ≥0} (hmap : Measure.map Φ ν ≤ (C : ℝ≥0∞) • σ)
    {A : ℕ → Lp ℝ 2 σ'} {a : Lp ℝ 2 σ'} {B : ℕ → Lp ℝ 2 σ} {b : Lp ℝ 2 σ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hAB : ∀ k, (A k : α → ℝ) =ᵐ[ν] fun x => (B k : β → ℝ) (Φ x)) :
    (a : α → ℝ) =ᵐ[ν] fun x => (b : β → ℝ) (Φ x) := by
  obtain ⟨R, -, hR⟩ := exists_lp_restriction_clm (E := ℝ) hνσ'
  have hZ : MemLp (fun x => (b : β → ℝ) (Φ x)) 2 ν := memLp_two_comp_of_map_le hΦ hmap (Lp.memLp b)
  have hlim1 : Tendsto (fun k => R (A k)) atTop (𝓝 (R a)) := (R.continuous.tendsto a).comp hA
  have hlim2 : Tendsto (fun k => R (A k)) atTop (𝓝 (hZ.toLp _)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb (k : ℕ) : dist (R (A k)) (hZ.toLp _) ≤
        1 * ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist (B k) b) :=
      dist_le_of_comp hΦ hmap zero_le_one _ _ _ _ (by
        filter_upwards [hR (A k), hZ.coeFn_toLp, hAB k] with x h1 h2 h3
        rw [h1, h2, h3, one_mul])
    have h0 := ((tendsto_iff_dist_tendsto_zero.mp hB).const_mul
      ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)).const_mul 1
    rw [mul_zero, mul_zero] at h0
    exact squeeze_zero (fun _ => dist_nonneg) hb h0
  have heq := tendsto_nhds_unique hlim1 hlim2
  have h := hR a
  rw [heq] at h
  exact h.symm.trans hZ.coeFn_toLp

end PaperFormalization.Internal.GT836TraceChart

end
