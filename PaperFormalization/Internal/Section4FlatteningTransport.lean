module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Internal.Section4FlatteningCore
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

noncomputable def section4FlatteningMap {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Section4FlatteningE n → Section4FlatteningE n := fun y =>
  a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + h₁ (Q y).fst +
      section4FlatteningDelta ε h₀ h₁ (Q y).fst * (((Q y).snd + ε) / (2 * ε))))

noncomputable def section4FlatteningInv {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Section4FlatteningE n → Section4FlatteningE n := fun x =>
  let t := (Q (x - a)).fst
  let s := (Q (x - a)).snd
  Q.symm (WithLp.toLp 2
    (t, 2 * ε * ((s + ε / 2 - h₁ t) / section4FlatteningDelta ε h₀ h₁ t) - ε))

theorem section4FlatteningMap_chart {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (y : Section4FlatteningE n) :
    Q (section4FlatteningMap ε h₀ h₁ a Q y - a) =
      WithLp.toLp 2 ((Q y).fst, -ε / 2 + h₁ (Q y).fst +
        section4FlatteningDelta ε h₀ h₁ (Q y).fst * (((Q y).snd + ε) / (2 * ε))) := by
  simp [section4FlatteningMap]

theorem section4FlatteningInv_chart {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (x : Section4FlatteningE n) :
    Q (section4FlatteningInv ε h₀ h₁ a Q x) =
      WithLp.toLp 2 ((Q (x - a)).fst,
        2 * ε * (((Q (x - a)).snd + ε / 2 - h₁ (Q (x - a)).fst) /
          section4FlatteningDelta ε h₀ h₁ (Q (x - a)).fst) - ε) := by
  simp [section4FlatteningInv]

private theorem section4Flattening_fraction_bounds {ε z : ℝ} (hε : 0 < ε)
    (hzlo : -ε < z) (hzhi : z < ε) :
    0 < (z + ε) / (2 * ε) ∧ (z + ε) / (2 * ε) < 1 := by
  constructor
  · apply div_pos <;> linarith
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * ε)).2
    linarith

theorem section4FlatteningMap_mapsTo {n : ℕ} (_hn : 2 ≤ n)
    {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningMap ε h₀ h₁ a Q)
      (section4FlatteningY Q ε R) (section4FlatteningW a Q ε R h₀ h₁) := by
  intro y hy
  simp only [section4FlatteningY, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨ht, hzabs⟩
  have hz : -ε < (Q y).snd ∧ (Q y).snd < ε := abs_lt.mp hzabs
  let t := (Q y).fst
  let z := (Q y).snd
  have htball : t ∈ Metric.ball 0 R := by simpa [t, Metric.mem_ball, dist_zero_right] using ht
  have hδ := section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball
  have hq := section4Flattening_fraction_bounds hε hz.1 hz.2
  have hqδ : 0 < section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε)) :=
    mul_pos hδ.2 hq.1
  have hqδlt : section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε)) <
      section4FlatteningDelta ε h₀ h₁ t := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hq.2 hδ.2
  have hcoord := section4FlatteningMap_chart ε h₀ h₁ a Q y
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero, section4FlatteningPair_one,
    Set.mem_ofPred_eq, Set.mem_univ, true_and]
  rw [hcoord]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨ht, ?_, ?_, by simpa [t, sub_zero] using ht⟩
  · dsimp [t, z] at *
    linarith
  · dsimp [t, z] at *
    calc
      -ε / 2 + h₁ t + section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε))
          < -ε / 2 + h₁ t + section4FlatteningDelta ε h₀ h₁ t := by linarith
      _ = ε / 2 + h₀ t := by simp [section4FlatteningDelta]; ring

theorem section4FlatteningInv_mapsTo {n : ℕ} (_hn : 2 ≤ n)
    {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningInv ε h₀ h₁ a Q)
      (section4FlatteningW a Q ε R h₀ h₁) (section4FlatteningY Q ε R) := by
  intro x hx
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero,
    section4FlatteningPair_one, Set.mem_ofPred_eq, Set.mem_univ, true_and] at hx
  rcases hx with ⟨ht, hlow, hup, hball⟩
  let t := (Q (x - a)).fst
  let s := (Q (x - a)).snd
  have ht' : ‖t‖ < R := by simpa [t] using ht
  have htball : t ∈ Metric.ball 0 R := by simpa [Metric.mem_ball, dist_zero_right] using ht'
  have hδ := section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball
  have hA : 0 < s + ε / 2 - h₁ t := by dsimp [t, s]; linarith
  have hAδ : s + ε / 2 - h₁ t < section4FlatteningDelta ε h₀ h₁ t := by
    dsimp [t, s, section4FlatteningDelta]
    linarith
  have hratio := section4Flattening_ratio_bounds hδ.2 hA hAδ
  have hz := section4FlatteningInv_chart ε h₀ h₁ a Q x
  simp only [section4FlatteningY, Set.mem_ofPred_eq]
  rw [hz]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨ht', abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hmul : 0 < 2 * ε * ((s + ε / 2 - h₁ t) /
        section4FlatteningDelta ε h₀ h₁ t) := mul_pos (by positivity) hratio.1
    dsimp [t, s] at *
    linarith
  · have hmul : 2 * ε * ((s + ε / 2 - h₁ t) /
        section4FlatteningDelta ε h₀ h₁ t) < 2 * ε := by
      simpa only [mul_one] using
        (mul_lt_mul_of_pos_left hratio.2 (by positivity : 0 < 2 * ε))
    dsimp [t, s] at *
    linarith



end PaperFormalization.Internal

end
