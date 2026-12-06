module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Basic.ENNReal.Real

/-! # Theorems 1.1 / 1.5 unit assembly: arithmetic and gradient helpers (UNIT-11 / UNIT-15)

Helpers for `Section5MainThm11Normalized` / `Section5MainThm15Normalized`: the affine correction of the thin setup is
Lipschitz with constant `‖bT‖ + |bN|` in the `(a, Q)` frame, so the gradient of `vPlus = V + affine`
exceeds that of `V` by at most `2K`; a constant absorption inequality; and the passage from real
gradient bounds to the ENNReal clauses of Theorems 1.1 / 1.5 at `sup_{∂Ω}|f| = 1`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- The affine correction `A + ⟪bT, t⟫ + bN z` in the `(a, Q)` frame is `(‖bT‖ + |bN|)`-Lipschitz. -/
theorem section5_unit_affine_sub_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a x y : EuclideanSpace ℝ (Fin n)) (A bN : ℝ) (bT : EuclideanSpace ℝ (Fin (n - 1))) :
    |(A + inner ℝ bT (Q (y - a)).fst + bN * (Q (y - a)).snd) -
      (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd)| ≤ (‖bT‖ + |bN|) * ‖y - x‖ := by
  have hz : Q (y - a) - Q (x - a) = Q (y - x) := by
    rw [← map_sub]; congr 1; abel
  have h1 : (Q (y - a)).fst - (Q (x - a)).fst = (Q (y - x)).fst := by
    rw [← WithLp.sub_fst, hz]
  have h2 : (Q (y - a)).snd - (Q (x - a)).snd = (Q (y - x)).snd := by
    rw [← WithLp.sub_snd, hz]
  have heq : (A + inner ℝ bT (Q (y - a)).fst + bN * (Q (y - a)).snd) -
      (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd) =
      inner ℝ bT (Q (y - x)).fst + bN * (Q (y - x)).snd := by
    rw [← h1, ← h2, inner_sub_right]; ring
  rw [heq]
  have hf : ‖(Q (y - x)).fst‖ ≤ ‖y - x‖ := (WithLp.norm_fst_le (x := Q (y - x))).trans (Q.norm_map _).le
  have hs : |(Q (y - x)).snd| ≤ ‖y - x‖ := by
    rw [← Real.norm_eq_abs]; exact (WithLp.norm_snd_le (x := Q (y - x))).trans (Q.norm_map _).le
  have hi : |inner ℝ bT (Q (y - x)).fst| ≤ ‖bT‖ * ‖y - x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  have hb : |bN * (Q (y - x)).snd| ≤ |bN| * ‖y - x‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  calc |inner ℝ bT (Q (y - x)).fst + bN * (Q (y - x)).snd|
      ≤ |inner ℝ bT (Q (y - x)).fst| + |bN * (Q (y - x)).snd| := abs_add_le _ _
    _ ≤ ‖bT‖ * ‖y - x‖ + |bN| * ‖y - x‖ := add_le_add hi hb
    _ = (‖bT‖ + |bN|) * ‖y - x‖ := by ring

/-- Gradient of `vPlus = V + affine` on the chart: `|∇vPlus| ≤ |∇V| + 2K` when `‖bT‖, |bN| ≤ K`. -/
theorem section5_unit_grad_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (U W : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) (hW : IsOpen W) (vPlus V : EuclideanSpace ℝ (Fin n) → ℝ)
    (A bN K : ℝ) (bT : EuclideanSpace ℝ (Fin (n - 1)))
    (hv : ContDiffOn ℝ 1 vPlus U) (hV : ContDiffOn ℝ 1 V W)
    (hdec : ∀ x ∈ W, vPlus x = V x + (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd))
    (hbT : ‖bT‖ ≤ K) (hbN : |bN| ≤ K) (x : EuclideanSpace ℝ (Fin n)) (hxU : x ∈ U)
    (hxW : x ∈ W) :
    ‖fderiv ℝ vPlus x‖ ≤ ‖fderiv ℝ V x‖ + 2 * K := by
  have hdv : DifferentiableAt ℝ vPlus x :=
    (hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
  have hdV : DifferentiableAt ℝ V x :=
    (hV.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hxW)
  have hsub : fderiv ℝ (fun y => vPlus y - V y) x = fderiv ℝ vPlus x - fderiv ℝ V x :=
    fderiv_sub hdv hdV
  have hK0 : 0 ≤ ‖bT‖ + |bN| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hlip : ‖fderiv ℝ (fun y => vPlus y - V y) x‖ ≤ ‖bT‖ + |bN| := by
    refine norm_fderiv_le_of_lip' ℝ hK0 ?_
    filter_upwards [hW.mem_nhds hxW] with y hy
    rw [hdec y hy, hdec x hxW, Real.norm_eq_abs]
    have key := section5_unit_affine_sub_le Q a x y A bN bT
    have hc : V y + (A + inner ℝ bT (Q (y - a)).fst + bN * (Q (y - a)).snd) - V y -
        (V x + (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd) - V x) =
        (A + inner ℝ bT (Q (y - a)).fst + bN * (Q (y - a)).snd) -
          (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd) := by ring
    rw [hc]; exact key
  rw [hsub] at hlip
  calc ‖fderiv ℝ vPlus x‖ = ‖fderiv ℝ V x + (fderiv ℝ vPlus x - fderiv ℝ V x)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖fderiv ℝ V x‖ + ‖fderiv ℝ vPlus x - fderiv ℝ V x‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ V x‖ + 2 * K := by linarith only [hlip, hbT, hbN]

/-- Constant absorption: `G ≤ c Y + d` with `m ≤ Y`, `0 < m ≤ 1` gives `G ≤ (Ctot / m) Y`
whenever `c + d ≤ Ctot`. -/
theorem section5_unit_absorb (G c d m Y Ctot : ℝ) (hm : 0 < m) (hmY : m ≤ Y) (hm1 : m ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ Ctot) (hG : G ≤ c * Y + d) : G ≤ Ctot / m * Y := by
  have hY : 0 < Y := hm.trans_le hmY
  have h1 : c * Y * m ≤ c * Y := by
    have := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hc hY.le); linarith only [this]
  have h2 : d * m ≤ d * Y := mul_le_mul_of_nonneg_left hmY hd
  have h3 : c * Y + d ≤ (c + d) / m * Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; nlinarith only [h1, h2]
  have h4 : (c + d) / m * Y ≤ Ctot / m * Y :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd hm.le) hY.le
  linarith only [hG, h3, h4]

/-- The rpow profile `q ^ e` (`e ≤ 0`) on `(0, qmax]` is at least `min 1 (qmax ^ e)`. -/
theorem section5_unit_rpow_lower (q qmax e : ℝ) (hq : 0 < q) (hqm : q ≤ qmax) (he : e ≤ 0) :
    min 1 (qmax ^ e) ≤ q ^ e :=
  (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hq hqm he)

/-- `min 1 (qmax ^ e)` is positive for `qmax > 0`. -/
theorem section5_unit_rpow_lower_pos (qmax e : ℝ) (hqm : 0 < qmax) : 0 < min 1 (qmax ^ e) :=
  lt_min one_pos (Real.rpow_pos_of_pos hqm e)

/-- Theorem 1.1 clauses at `Aφ = 1` from the two real regime bounds. -/
theorem section5_unit11_clauses (μ γ α κ C q G : ℝ) (Aφ : ℝ≥0∞) (hA : Aφ = 1) (hμ : 0 < μ)
    (hlt : γ < 1 / μ ↔ 1 < α) (hgt : 1 / μ < γ ↔ α < 1)
    (hnc : μ * γ ≠ 1 → G ≤ C * q ^ ((min α 1 - 1) / 2))
    (hc : μ * γ = 1 → G ≤ C * (1 + κ * |Real.log q|)) :
    (γ < 1 / μ → ENNReal.ofReal G ≤ ENNReal.ofReal C * Aφ) ∧
    (γ = 1 / μ → ENNReal.ofReal G ≤ ENNReal.ofReal (C * (1 + κ * |Real.log q|)) * Aφ) ∧
    (1 / μ < γ → ENNReal.ofReal G ≤ ENNReal.ofReal (C * q ^ ((α - 1) / 2)) * Aφ) := by
  subst hA
  simp only [mul_one]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hne : μ * γ ≠ 1 := by
      have := (lt_div_iff₀ hμ).1 h; intro h'; linarith only [this, h']
    have hmin : min α 1 = 1 := min_eq_right (hlt.1 h).le
    have hb := hnc hne
    rw [hmin, sub_self, zero_div, Real.rpow_zero, mul_one] at hb
    exact ENNReal.ofReal_le_ofReal hb
  · have heq : μ * γ = 1 := by rw [h]; field_simp
    exact ENNReal.ofReal_le_ofReal (hc heq)
  · have hne : μ * γ ≠ 1 := by
      have := (div_lt_iff₀ hμ).1 h; intro h'; linarith only [this, h']
    have hmin : min α 1 = α := min_eq_left (hgt.1 h).le
    have hb := hnc hne
    rw [hmin] at hb
    exact ENNReal.ofReal_le_ofReal hb

/-- Theorem 1.5 clauses at `Aφ = 1` from the real bound `G ≤ C q^{(min(α₀,1) − 1)/2}`. -/
theorem section5_unit15_clauses (c γ α₀ C q G : ℝ) (Aφ : ℝ≥0∞) (hA : Aφ = 1)
    (hle : γ ≤ c ↔ 1 ≤ α₀) (hgt : c < γ ↔ α₀ < 1)
    (hG : G ≤ C * q ^ ((min α₀ 1 - 1) / 2)) :
    (γ ≤ c → ENNReal.ofReal G ≤ ENNReal.ofReal C * Aφ) ∧
    (c < γ → ENNReal.ofReal G ≤ ENNReal.ofReal (C * q ^ ((α₀ - 1) / 2)) * Aφ) := by
  subst hA
  simp only [mul_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmin : min α₀ 1 = 1 := min_eq_right (hle.1 h)
    rw [hmin, sub_self, zero_div, Real.rpow_zero, mul_one] at hG
    exact ENNReal.ofReal_le_ofReal hG
  · have hmin : min α₀ 1 = α₀ := min_eq_left (hgt.1 h).le
    rw [hmin] at hG
    exact ENNReal.ofReal_le_ofReal hG

/-- Points of `Ω_{R₀/2}` lie in `U`, in the chart `W = gapSet(univ, R₀)`, in `gapSet(univ, R₀/2)`,
and have tangential coordinate of norm `< R₀/2`. -/
theorem section5_unit_gap_facts {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R₀ : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀) (hR₀ : 0 < R₀)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 2)) :
    x ∈ U ∧ x ∈ W ∧ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2) ∧
      ‖(Q (x - a)).fst‖ < R₀ / 2 := by
  obtain ⟨hxU, h1, h2, h3, h4⟩ := hx
  have h4' : ‖(Q (x - a)).fst‖ < R₀ / 2 := by rw [sub_zero] at h4; exact h4
  refine ⟨hxU, ?_, ⟨Set.mem_univ _, h1, h2, h3, h4⟩, h4'⟩
  rw [hW]
  exact ⟨Set.mem_univ _, h1, h2, h3, by rw [sub_zero]; linarith only [h4', hR₀]⟩

/-- On `Ω_{R₀/2}` with `0 < ε < R₀/4`: `0 < q ≤ R₀/4 + R₀²/4`. -/
theorem section5_unit_q_bounds (ε R₀ s : ℝ) (hε : 0 < ε) (hε_small : ε < R₀ / 4) (hs0 : 0 ≤ s)
    (hs : s < R₀ / 2) : 0 < ε + s ^ 2 ∧ ε + s ^ 2 ≤ R₀ / 4 + R₀ ^ 2 / 4 := by
  have h2 : s ^ 2 ≤ (R₀ / 2) ^ 2 := pow_le_pow_left₀ hs0 hs.le 2
  constructor
  · positivity
  · nlinarith only [h2, hε_small]

end PaperFormalization.Internal

end
