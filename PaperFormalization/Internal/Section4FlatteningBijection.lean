module

public import PaperFormalization.Internal.Section4FlatteningTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

theorem section4Flattening_leftInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.LeftInvOn (section4FlatteningInv ε h₀ h₁ a Q)
      (section4FlatteningMap ε h₀ h₁ a Q) (section4FlatteningY Q ε R) := by
  intro y hy
  simp only [section4FlatteningY, Set.mem_ofPred_eq] at hy
  let t := (Q y).fst
  let z := (Q y).snd
  have htball : t ∈ Metric.ball 0 R := by
    simpa [t, Metric.mem_ball, dist_zero_right] using hy.1
  have hδ := section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball
  have hscalar : 2 * ε * (((-ε / 2 + h₁ t +
      section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε)) + ε / 2 - h₁ t) /
        section4FlatteningDelta ε h₀ h₁ t)) - ε = z := by
    have hnum : -ε / 2 + h₁ t +
        section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε)) + ε / 2 - h₁ t =
        section4FlatteningDelta ε h₀ h₁ t * ((z + ε) / (2 * ε)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt hδ.2)]
    field_simp [ne_of_gt hε]
    <;> ring
  apply Q.injective
  rw [section4FlatteningInv_chart, section4FlatteningMap_chart]
  apply WithLp.ofLp_injective
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  apply Prod.ext
  · rfl
  · simpa [section4FlatteningDelta, t, z] using hscalar

theorem section4Flattening_rightInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.RightInvOn (section4FlatteningInv ε h₀ h₁ a Q)
      (section4FlatteningMap ε h₀ h₁ a Q) (section4FlatteningW a Q ε R h₀ h₁) := by
  intro x hx
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero,
    section4FlatteningPair_one, Set.mem_ofPred_eq, Set.mem_univ, true_and] at hx
  rcases hx with ⟨ht, hlow, hup, hball⟩
  let t := (Q (x - a)).fst
  let s := (Q (x - a)).snd
  let δ := section4FlatteningDelta ε h₀ h₁ t
  have htball : t ∈ Metric.ball 0 R := by
    simpa [t, Metric.mem_ball, dist_zero_right] using ht
  have hδ := section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball
  have hz : -ε < 2 * ε * ((s + ε / 2 - h₁ t) / δ) - ε ∧
      2 * ε * ((s + ε / 2 - h₁ t) / δ) - ε < ε := by
    have hA : 0 < s + ε / 2 - h₁ t := by dsimp [t, s]; linarith
    have hAδ : s + ε / 2 - h₁ t < δ := by
      dsimp [δ, t, s, section4FlatteningDelta]
      linarith
    have hratio := section4Flattening_ratio_bounds hδ.2 hA hAδ
    constructor
    · have hmul := mul_pos (by positivity : 0 < 2 * ε) hratio.1
      dsimp [δ, t, s] at *
      linarith
    · have hmul : 2 * ε * ((s + ε / 2 - h₁ t) / δ) < 2 * ε := by
        simpa only [mul_one] using
          (mul_lt_mul_of_pos_left hratio.2 (by positivity : 0 < 2 * ε))
      dsimp [δ, t, s] at *
      linarith
  let z := 2 * ε * ((s + ε / 2 - h₁ t) / δ) - ε
  have hxcoord : Q (x - a) = WithLp.toLp 2 (t, s) := by
    apply WithLp.ofLp_injective
    rw [Q.map_sub]
    simp only [WithLp.ofLp_sub]
    apply Prod.ext
    · simp [t, Q.map_sub]
    · simp [s, Q.map_sub]
  have hratio : (z + ε) / (2 * ε) = (s + ε / 2 - h₁ t) / δ := by
    have hz' : z + ε = 2 * ε * ((s + ε / 2 - h₁ t) / δ) := by
      dsimp [z]
      ring
    rw [hz']
    exact mul_div_cancel_left₀ _ (by positivity)
  have hscalar : -ε / 2 + h₁ t + δ * ((z + ε) / (2 * ε)) = s := by
    rw [hratio, mul_comm δ, div_mul_cancel₀ _ (ne_of_gt hδ.2)]
    ring
  have hflat : Q (section4FlatteningMap ε h₀ h₁ a Q
      (section4FlatteningInv ε h₀ h₁ a Q x) - a) = WithLp.toLp 2 (t, s) := by
    rw [section4FlatteningMap_chart, section4FlatteningInv_chart]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    exact congrArg (fun v => WithLp.toLp 2 (t, v)) hscalar
  apply Q.injective
  calc
    Q (section4FlatteningMap ε h₀ h₁ a Q
        (section4FlatteningInv ε h₀ h₁ a Q x)) =
        Q a + Q (section4FlatteningMap ε h₀ h₁ a Q
          (section4FlatteningInv ε h₀ h₁ a Q x) - a) := by
      rw [← Q.map_add]
      congr 1
      abel
    _ = Q a + WithLp.toLp 2 (t, s) := by rw [hflat]
    _ = Q a + Q (x - a) := by rw [hxcoord]
    _ = Q (a + (x - a)) := by rw [Q.map_add]
    _ = Q x := by congr 1; abel

theorem section4Flattening_bijOn {n : ℕ} (_hn : 2 ≤ n) {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.BijOn (section4FlatteningMap ε h₀ h₁ a Q)
      (section4FlatteningY Q ε R) (section4FlatteningW a Q ε R h₀ h₁) := by
  have hm := section4FlatteningMap_mapsTo (n := n) _hn hε hc₁ h₀ h₁ hgeom a Q
  have hi := section4Flattening_leftInvOn hε hc₁ h₀ h₁ hgeom a Q
  have hj := section4Flattening_rightInvOn hε hc₁ h₀ h₁ hgeom a Q
  refine ⟨hm, ?_, ?_⟩
  · intro x hx y hy hxy
    calc
      x = section4FlatteningInv ε h₀ h₁ a Q (section4FlatteningMap ε h₀ h₁ a Q x) :=
        (hi hx).symm
      _ = section4FlatteningInv ε h₀ h₁ a Q (section4FlatteningMap ε h₀ h₁ a Q y) :=
        congrArg _ hxy
      _ = y := hi hy
  · intro x hx
    refine ⟨section4FlatteningInv ε h₀ h₁ a Q x, ?_, ?_⟩
    · exact (section4FlatteningInv_mapsTo (n := n) _hn hε hc₁ h₀ h₁ hgeom a Q) hx
    · exact hj hx


end PaperFormalization.Internal
