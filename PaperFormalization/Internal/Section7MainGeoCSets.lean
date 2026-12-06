module

public import PaperFormalization.Internal.Section7MainGeoCFrame
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section4C2Graph

/-! # Theorem 1.2, geometry of the unit configuration: gap, faces, gap chart and translated inclusions

In the frame `Q x = (x′, xₙ)`: the inclusions are `ε` apart, the faces `z = ±h(‖t‖)` lie on `∂B(±eₙ, 1)`, the gap
chart over `B(0, R₀)` lies in `U`, and `Dᵢ` is `Bᵢ` translated by `±(ε/2) eₙ`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

section

variable {n : ℕ} {hn : 2 ≤ n}
  {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}

/-- The last frame coordinate of a point of `B(a eₙ, 1)` is within `1` of `a`. -/
theorem section7_geoC_snd_near (hQ : t7_frame n hn Q) {x : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hx : ‖x - a • t7eN n hn‖ < 1) : a - 1 < (Q x).snd ∧ (Q x).snd < a + 1 := by
  have h1 := section7_geoC_frame_norm_sq hQ x a
  have hN := norm_nonneg (x - a • t7eN n hn)
  have hF := sq_nonneg ‖(Q x).fst‖
  have h2 : ((Q x).snd - a) ^ 2 < 1 := by nlinarith
  have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h2)
  constructor <;> linarith [h3.1, h3.2]

/-- The inclusions are `ε` apart. -/
theorem section7_geoC_gap (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (t7D n hn ε 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y := by
  intro x hx y hy
  obtain ⟨Q, hQ⟩ := section7_geoC_frame_exists n hn
  have hx' : ‖x - (1 + ε / 2) • t7eN n hn‖ < 1 := by
    have : dist x ((if (0 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) < 1 := hx
    simpa only [↓reduceIte, dist_eq_norm] using this
  have hy' : ‖y - (-(1 + ε / 2)) • t7eN n hn‖ < 1 := by
    have : dist y ((if (1 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) < 1 := hy
    simpa only [section7_geoC_fin_one_ne_zero, ↓reduceIte, dist_eq_norm] using this
  have ha := (section7_geoC_snd_near hQ hx').1
  have hb := (section7_geoC_snd_near hQ hy').2
  have h3 := section7_geoC_frame_norm_sq hQ (x - y) 0
  rw [zero_smul, sub_zero, map_sub] at h3
  simp only [WithLp.sub_snd, sub_zero] at h3
  rw [dist_eq_norm]
  have hF := sq_nonneg ‖(Q x - Q y).fst‖
  have hN := norm_nonneg (x - y)
  have hgt : ε ^ 2 < ‖x - y‖ ^ 2 := by nlinarith
  nlinarith

/-- The faces `z = ±h(‖t‖)` (`ε = 0`, `a = 0`) lie on the spheres `∂B(±eₙ, 1)`. -/
theorem section7_geoC_faces {R₀ : ℝ} (hR₀ : R₀ < 1) (hQ : t7_frame n hn Q)
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) (hh : t7_graphs n R₀ h) (i : Fin 2) :
    Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx
  obtain ⟨hxr, hxz⟩ := hx
  simp only [sub_zero] at hxr hxz
  have hval := hh i (Q x).fst (mem_ball_zero_iff.2 hxr)
  show x ∈ frontier (Metric.ball ((if i = 0 then (1 : ℝ) else -1) • t7eN n hn) 1)
  rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_eq_norm]
  have hn2 := section7_geoC_frame_norm_sq hQ x (if i = 0 then (1 : ℝ) else -1)
  have hs0 := norm_nonneg (Q x).fst
  have hs1 : ‖(Q x).fst‖ < 1 := hxr.trans hR₀
  have hpos : 0 ≤ 1 - ‖(Q x).fst‖ ^ 2 := by nlinarith
  have hr2 := Real.sq_sqrt hpos
  have key : ‖x - (if i = 0 then (1 : ℝ) else -1) • t7eN n hn‖ ^ 2 = 1 := by
    rw [hn2, hxz, hval]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, t7hgr]
      linear_combination hr2
    · simp only [hi, ↓reduceIte, t7hgr]
      linear_combination hr2
  have := norm_nonneg (x - (if i = 0 then (1 : ℝ) else -1) • t7eN n hn)
  nlinarith

/-- The gap chart over `B(0, R₀)` lies in `U`. -/
theorem section7_geoC_gapSet_sub {ε R₀ : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hR₀ : R₀ < 1)
    (hQ : t7_frame n hn Q) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hh : t7_graphs n R₀ h) :
    Section3.section3GapSet Set.univ 0 Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ t7U n hn ε := by
  rintro x ⟨-, hxr, hlo, hhi, -⟩
  simp only [sub_zero] at hxr hlo hhi
  have h0 := hh 0 (Q x).fst (mem_ball_zero_iff.2 hxr)
  have h1 := hh 1 (Q x).fst (mem_ball_zero_iff.2 hxr)
  simp only [section7_geoC_fin_one_ne_zero, ↓reduceIte] at h0 h1
  rw [h0] at hhi
  rw [h1] at hlo
  simp only [t7hgr] at hlo hhi
  have hs0 := norm_nonneg (Q x).fst
  have hs1 : ‖(Q x).fst‖ < 1 := hxr.trans hR₀
  have hpos : 0 ≤ 1 - ‖(Q x).fst‖ ^ 2 := by nlinarith
  have hr0 := Real.sqrt_nonneg (1 - ‖(Q x).fst‖ ^ 2)
  have hr2 := Real.sq_sqrt hpos
  have hr1 : Real.sqrt (1 - ‖(Q x).fst‖ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hA := section7_geoC_frame_norm_sq hQ x 0
  rw [zero_smul, sub_zero, sub_zero] at hA
  refine ⟨?_, ?_⟩
  · show x ∈ Metric.ball 0 5
    rw [mem_ball_zero_iff]
    have hz : |(Q x).snd| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hz2 : (Q x).snd ^ 2 < 4 := by nlinarith [abs_nonneg (Q x).snd, sq_abs (Q x).snd]
    have hx2 : ‖x‖ ^ 2 < 25 := by nlinarith
    nlinarith [norm_nonneg x]
  · show x ∉ closure (Metric.ball ((if (0 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) 1 ∪
      Metric.ball ((if (1 : Fin 2) = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) 1)
    simp only [section7_geoC_fin_one_ne_zero, ↓reduceIte]
    rw [closure_union, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
    rintro (hx | hx) <;> rw [Metric.mem_closedBall, dist_eq_norm] at hx
    · have hB := section7_geoC_frame_norm_sq hQ x (1 + ε / 2)
      have hN := norm_nonneg (x - (1 + ε / 2) • t7eN n hn)
      have hle : ‖x - (1 + ε / 2) • t7eN n hn‖ ^ 2 ≤ 1 := by nlinarith
      have hp := mul_pos (show 0 < 1 + ε / 2 - (Q x).snd - Real.sqrt (1 - ‖(Q x).fst‖ ^ 2) by linarith)
        (show 0 < 1 + ε / 2 - (Q x).snd + Real.sqrt (1 - ‖(Q x).fst‖ ^ 2) by linarith)
      nlinarith
    · have hB := section7_geoC_frame_norm_sq hQ x (-(1 + ε / 2))
      have hN := norm_nonneg (x - (-(1 + ε / 2)) • t7eN n hn)
      have hle : ‖x - (-(1 + ε / 2)) • t7eN n hn‖ ^ 2 ≤ 1 := by nlinarith
      have hp := mul_pos (show 0 < (Q x).snd + (1 + ε / 2) - Real.sqrt (1 - ‖(Q x).fst‖ ^ 2) by linarith)
        (show 0 < (Q x).snd + (1 + ε / 2) + Real.sqrt (1 - ‖(Q x).fst‖ ^ 2) by linarith)
      nlinarith

/-- The inclusions are the reference shapes translated by `±(ε/2) eₙ`. -/
theorem section7_geoC_D_image {ε : ℝ} (hQ : t7_frame n hn Q) (i : Fin 2) :
    (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => (0 : EuclideanSpace ℝ (Fin n)) + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
        (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [section7_geoC_frame_symm_eN hQ]
  have hc : (if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn =
      (if i = 0 then (1 : ℝ) else -1) • t7eN n hn + (if i = 0 then ε / 2 else -ε / 2) • t7eN n hn := by
    rw [← add_smul]
    congr 1
    split_ifs <;> ring
  show Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) 1 =
    _ '' Metric.ball ((if i = 0 then (1 : ℝ) else -1) • t7eN n hn) 1
  rw [hc]
  ext y
  simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, zero_add]
  constructor
  · intro hy
    refine ⟨y - (if i = 0 then ε / 2 else -ε / 2) • t7eN n hn, ?_, by abel⟩
    convert hy using 2
    abel
  · rintro ⟨x, hx, rfl⟩
    convert hx using 2
    abel

end

end PaperFormalization.Internal

end
