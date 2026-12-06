module

public import PaperFormalization.Internal.Section3LocalChartMaps
import PaperFormalization.Internal.Section4FlatteningBijection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: bijection of the slab onto the gap patch -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Bij

variable {n : ℕ}

theorem section3LocalChartMap_mapsTo (hn : 2 ≤ n) {R c₁ c₂ ε r ρ : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hc₁ : 0 < c₁) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (ρ * r) ⊆ Metric.ball 0 R) :
    Set.MapsTo (section3LocalChartMap ε h a Q ξ r) (section3LocalChartSlab Q r ρ)
      (section3GapSet Set.univ a Q ε R h ξ (ρ * r)) := by
  intro z hz
  obtain ⟨hY, hξ⟩ := section3LocalChartT_mem Q hr hε hball hz
  have hW := section4FlatteningMap_mapsTo (n := n) hn hε hc₁ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q hY
  rw [section4FlatteningW, section3LocalChart_pair_eq] at hW
  rcases hW with ⟨-, ht, hlo, hup, -⟩
  refine ⟨Set.mem_univ _, ht, hlo, hup, ?_⟩
  show ‖(Q (section4FlatteningMap ε (h 0) (h 1) a Q (section3LocalChartT Q ξ r ε z) - a)).fst -
    ξ‖ < ρ * r
  rw [section4FlatteningMap_chart]
  simpa using hξ

theorem section3LocalChartInv_mapsTo (hn : 2 ≤ n) {R c₁ c₂ ε r ρ : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hc₁ : 0 < c₁) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) :
    Set.MapsTo (section3LocalChartInv ε h a Q ξ r)
      (section3GapSet Set.univ a Q ε R h ξ (ρ * r)) (section3LocalChartSlab Q r ρ) := by
  intro x hx
  have hY := section4FlatteningInv_mapsTo (n := n) hn hε hc₁ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q (section3LocalChart_gap_subset a Q ε R h ξ (ρ * r) hx)
  obtain ⟨-, hY2⟩ := hY
  rcases hx with ⟨-, -, -, -, hξ⟩
  have hc := section4FlatteningInv_chart ε (h 0) (h 1) a Q x
  constructor
  · show ‖(Q (section3LocalChartTinv Q ξ r ε
      (section4FlatteningInv ε (h 0) (h 1) a Q x))).fst‖ < ρ
    rw [section3LocalChartTinv_chart, hc]
    simp only [WithLp.toLp_fst]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    calc r⁻¹ * ‖(Q (x - a)).fst - ξ‖ < r⁻¹ * (ρ * r) :=
          mul_lt_mul_of_pos_left hξ (inv_pos.mpr hr)
      _ = ρ := by field_simp
  · show |(Q (section3LocalChartTinv Q ξ r ε
      (section4FlatteningInv ε (h 0) (h 1) a Q x))).snd| < r
    rw [section3LocalChartTinv_chart]
    simp only [WithLp.toLp_snd]
    rw [abs_mul, abs_of_pos (div_pos hr hε)]
    calc r / ε * |(Q (section4FlatteningInv ε (h 0) (h 1) a Q x)).snd| < r / ε * ε :=
          mul_lt_mul_of_pos_left hY2 (div_pos hr hε)
      _ = r := by field_simp

theorem section3LocalChart_left_inv {R c₁ c₂ ε r ρ : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hc₁ : 0 < c₁) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (ρ * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r ρ) :
    section3LocalChartInv ε h a Q ξ r (section3LocalChartMap ε h a Q ξ r z) = z := by
  obtain ⟨hY, -⟩ := section3LocalChartT_mem Q hr hε hball hz
  have hli := section4Flattening_leftInvOn hε hc₁ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q hY
  show section3LocalChartTinv Q ξ r ε (section4FlatteningInv ε (h 0) (h 1) a Q
    (section4FlatteningMap ε (h 0) (h 1) a Q (section3LocalChartT Q ξ r ε z))) = z
  rw [hli]
  exact section3LocalChartTinv_T Q hr.ne' hε.ne' ξ z

theorem section3LocalChart_right_inv {R c₁ c₂ ε r s : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hc₁ : 0 < c₁) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) {x : Section4FlatteningE n}
    (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ s) :
    section3LocalChartMap ε h a Q ξ r (section3LocalChartInv ε h a Q ξ r x) = x := by
  show section4FlatteningMap ε (h 0) (h 1) a Q (section3LocalChartT Q ξ r ε
    (section3LocalChartTinv Q ξ r ε (section4FlatteningInv ε (h 0) (h 1) a Q x))) = x
  rw [section3LocalChartT_Tinv Q hr.ne' hε.ne']
  exact section4Flattening_rightInvOn hε hc₁ (h 0) (h 1) (section3LocalChart_geom_pair hg) a Q
    (section3LocalChart_gap_subset a Q ε R h ξ s hx)

theorem section3LocalChartMap_bijOn (hn : 2 ≤ n) {R c₁ c₂ ε r ρ : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hc₁ : 0 < c₁) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (ρ * r) ⊆ Metric.ball 0 R) :
    Set.BijOn (section3LocalChartMap ε h a Q ξ r) (section3LocalChartSlab Q r ρ)
      (section3GapSet Set.univ a Q ε R h ξ (ρ * r)) := by
  refine Set.InvOn.bijOn (f' := section3LocalChartInv ε h a Q ξ r) ⟨?_, ?_⟩
    (section3LocalChartMap_mapsTo hn hε hr hc₁ hg a Q hball)
    (section3LocalChartInv_mapsTo hn hε hr hc₁ hg a Q ξ)
  · intro z hz
    exact section3LocalChart_left_inv hε hr hc₁ hg a Q hball hz
  · intro x hx
    exact section3LocalChart_right_inv hε hr hc₁ hg a Q ξ hx

end Bij

end PaperFormalization.Internal
