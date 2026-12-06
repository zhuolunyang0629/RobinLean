module

public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHGapPathArith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Section 5 (Lemma 5.5): increment along a flattened straight path

`section5_uh_gap_path_increment`: if `v` is differentiable with `‖Dv‖ ≤ L` at every gap point over
the horizontal segment `[t_x, t_y]` (inside the chart ball), and the gap height along the segment is
at most `Λ` times the gap height at `t_x`, then
`|v y - v x| ≤ L ((1 + 3c₂)‖Δt‖ + Λ (|Δs| + 3c₂‖Δt‖))`. No `ε` restriction is needed. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Increment of `v` along the flattened straight path between two chart points `u`, `w` of the
gap (chart coordinates). -/
theorem section5_uh_gap_path_increment_chart {n : ℕ} {R c₁ c₂ ε Λ L : ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hL : 0 ≤ L) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₁ : 0 ≤ c₁) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {u w : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    (hseg : segment ℝ u.fst w.fst ⊆ Metric.ball 0 R)
    (hu₁ : -ε / 2 + h 1 u.fst < u.snd) (hu₂ : u.snd < ε / 2 + h 0 u.fst)
    (hw₁ : -ε / 2 + h 1 w.fst < w.snd) (hw₂ : w.snd < ε / 2 + h 0 w.fst)
    (hΛ : ∀ t ∈ segment ℝ u.fst w.fst,
      ε + h 0 t - h 1 t ≤ Λ * (ε + h 0 u.fst - h 1 u.fst))
    (hv : ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ), p.fst ∈ segment ℝ u.fst w.fst →
      -ε / 2 + h 1 p.fst < p.snd → p.snd < ε / 2 + h 0 p.fst →
      DifferentiableAt ℝ v (a + Q.symm p) ∧ ‖fderiv ℝ v (a + Q.symm p)‖ ≤ L) :
    |v (a + Q.symm w) - v (a + Q.symm u)| ≤ L * ((1 + 3 * c₂) * ‖w.fst - u.fst‖ +
      Λ * (|w.snd - u.snd| + 3 * c₂ * ‖w.fst - u.fst‖)) := by
  have hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      0 < ε + h 0 t - h 1 t := by
    intro t ht
    have h1 := hg.2.1 t ht
    have h2 : 0 ≤ c₁ * ‖t‖ ^ 2 := by positivity
    linarith
  have huR : u.fst ∈ Metric.ball 0 R := hseg (left_mem_segment ℝ _ _)
  have hwR : w.fst ∈ Metric.ball 0 R := hseg (right_mem_segment ℝ _ _)
  have hδu0 := hδ _ huR
  have hδw0 := hδ _ hwR
  have hΛ0 : 0 ≤ Λ := by
    by_contra hneg
    have h1 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hδu0
    have h2 := hΛ u.fst (left_mem_segment ℝ _ _)
    linarith
  obtain ⟨σu, hσu⟩ : ∃ σu : ℝ,
      σu = (u.snd - (h 1 u.fst - ε / 2)) / (ε + h 0 u.fst - h 1 u.fst) := ⟨_, rfl⟩
  obtain ⟨σw, hσw⟩ : ∃ σw : ℝ,
      σw = (w.snd - (h 1 w.fst - ε / 2)) / (ε + h 0 w.fst - h 1 w.fst) := ⟨_, rfl⟩
  have hσuδ : σu * (ε + h 0 u.fst - h 1 u.fst) = u.snd - (h 1 u.fst - ε / 2) := by
    rw [hσu]; exact div_mul_cancel₀ _ hδu0.ne'
  have hσwδ : σw * (ε + h 0 w.fst - h 1 w.fst) = w.snd - (h 1 w.fst - ε / 2) := by
    rw [hσw]; exact div_mul_cancel₀ _ hδw0.ne'
  have hσu0 : 0 < σu := by rw [hσu]; exact div_pos (by linarith) hδu0
  have hσu1 : σu < 1 := by rw [hσu, div_lt_one hδu0]; linarith
  have hσw0 : 0 < σw := by rw [hσw]; exact div_pos (by linarith) hδw0
  have hσw1 : σw < 1 := by rw [hσw, div_lt_one hδw0]; linarith
  obtain ⟨Δt, hΔt⟩ : ∃ Δt, Δt = w.fst - u.fst := ⟨_, rfl⟩
  have hlip : ∀ i : Fin 2, |h i w.fst - h i u.fst| ≤ c₂ * ‖Δt‖ := fun i => by
    rw [hΔt]; exact section5_uh_graph_lipschitz hg hc₂ i hwR huR
  have hΔσ := section5_uh_relative_height_diff hδu0 hσw0 hσw1 hσuδ hσwδ (hlip 0) (hlip 1)
  obtain ⟨B, hB⟩ : ∃ B, B = |w.snd - u.snd| + 3 * c₂ * ‖Δt‖ := ⟨_, rfl⟩
  rw [← hB] at hΔσ
  -- horizontal part and its membership
  have hTseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, u.fst + τ • Δt ∈ segment ℝ u.fst w.fst := by
    intro τ hτ
    rw [segment_eq_image', ← hΔt]
    exact ⟨τ, hτ, rfl⟩
  have hστ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      0 < σu + τ * (σw - σu) ∧ σu + τ * (σw - σu) < 1 := by
    intro τ hτ
    obtain ⟨h0, h1⟩ := hτ
    have e : σu + τ * (σw - σu) = (1 - τ) * σu + τ * σw := by ring
    rw [e]
    rcases h0.eq_or_lt with h0' | h0'
    · subst h0'; constructor <;> linarith
    rcases h1.eq_or_lt with h1' | h1'
    · subst h1'; constructor <;> linarith
    have a1 := mul_pos (sub_pos.2 h1') hσu0
    have a2 := mul_pos h0' hσw0
    have a3 := mul_lt_mul_of_pos_left hσu1 (sub_pos.2 h1')
    have a4 := mul_lt_mul_of_pos_left hσw1 h0'
    constructor <;> linarith
  have hdh : ∀ i : Fin 2, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      DifferentiableAt ℝ (h i) t := fun i t ht =>
    ((hg.1 i).2.2.differentiableOn_one).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  -- the path
  obtain ⟨P, hP⟩ : ∃ P : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ), ∀ τ,
      P τ = WithLp.toLp 2 (u.fst + τ • Δt, (h 1 (u.fst + τ • Δt) - ε / 2) +
        (σu + τ * (σw - σu)) * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt))) :=
    ⟨_, fun τ => rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ → ℝ, ∀ τ, S' τ = fderiv ℝ (h 1) (u.fst + τ • Δt) Δt +
      ((σw - σu) * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt)) +
        (σu + τ * (σw - σu)) * (fderiv ℝ (h 0) (u.fst + τ • Δt) Δt -
          fderiv ℝ (h 1) (u.fst + τ • Δt) Δt)) := ⟨_, fun τ => rfl⟩
  have hPfst : ∀ τ, (P τ).fst = u.fst + τ • Δt := fun τ => by rw [hP, WithLp.toLp_fst]
  have hPsnd : ∀ τ, (P τ).snd = (h 1 (u.fst + τ • Δt) - ε / 2) +
      (σu + τ * (σw - σu)) * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt)) :=
    fun τ => by rw [hP, WithLp.toLp_snd]
  have hPd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt P (WithLp.toLp 2 (Δt, S' τ)) τ := by
    intro τ hτ
    have hTR := hseg (hTseg τ hτ)
    have hfun : P = fun τ : ℝ => WithLp.toLp 2 (u.fst + τ • Δt, (h 1 (u.fst + τ • Δt) - ε / 2) +
        (σu + τ * (σw - σu)) * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt))) :=
      funext hP
    rw [hfun, hS']
    exact section5_uh_path_hasDerivAt h ε σu (σw - σu) τ u.fst Δt (hdh 0 _ hTR) (hdh 1 _ hTR)
  have hγd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ => a + Q.symm (P τ))
      (Q.symm (WithLp.toLp 2 (Δt, S' τ))) τ := fun τ hτ =>
    ((Q.symm.hasFDerivAt (x := P τ)).comp_hasDerivAt τ (hPd τ hτ)).const_add a
  have hvP : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ v (a + Q.symm (P τ)) ∧
      ‖fderiv ℝ v (a + Q.symm (P τ))‖ ≤ L := by
    intro τ hτ
    have hTR := hseg (hTseg τ hτ)
    obtain ⟨hs0, hs1⟩ := hστ τ hτ
    have hm := section5_uh_flat_height_mem (hδ _ hTR) hs0 hs1
    refine hv (P τ) ?_ ?_ ?_
    · rw [hPfst]; exact hTseg τ hτ
    · rw [hPfst, hPsnd]; exact hm.1
    · rw [hPfst, hPsnd]; exact hm.2
  have hspeed : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖Q.symm (WithLp.toLp 2 (Δt, S' τ))‖ ≤
      (1 + 3 * c₂) * ‖Δt‖ + Λ * B := by
    intro τ hτ
    have hTR := hseg (hTseg τ hτ)
    obtain ⟨hs0, hs1⟩ := hστ τ hτ
    have hD : ∀ i : Fin 2, |fderiv ℝ (h i) (u.fst + τ • Δt) Δt| ≤ c₂ * ‖Δt‖ := by
      intro i
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (h i) (u.fst + τ • Δt)).le_opNorm Δt).trans
        (mul_le_mul_of_nonneg_right (section3_graph_deriv_norm_le hg hc₂ i hTR) (norm_nonneg _))
    have hδτ := hδ _ hTR
    have hBτ : |σw - σu| * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt)) ≤ Λ * B := by
      calc |σw - σu| * (ε + h 0 (u.fst + τ • Δt) - h 1 (u.fst + τ • Δt))
          ≤ |σw - σu| * (Λ * (ε + h 0 u.fst - h 1 u.fst)) :=
            mul_le_mul_of_nonneg_left (hΛ _ (hTseg τ hτ)) (abs_nonneg _)
        _ = Λ * ((ε + h 0 u.fst - h 1 u.fst) * |σw - σu|) := by ring
        _ ≤ Λ * B := mul_le_mul_of_nonneg_left hΔσ hΛ0
    have hS := section5_uh_flat_speed_le (hD 0) (hD 1) hs0 hs1 hδτ hBτ
    rw [← hS' τ] at hS
    rw [LinearIsometryEquiv.norm_map]
    have hpn := section5_uh_toLp_norm_le Δt (S' τ)
    linarith
  have hmain := section5_uh_abs_sub_le_of_path (γ := fun τ => a + Q.symm (P τ))
    (γ' := fun τ => Q.symm (WithLp.toLp 2 (Δt, S' τ))) hL hγd hvP hspeed
  have hP0 : P 0 = u := by
    have e1 : u.fst + (0 : ℝ) • Δt = u.fst := by rw [zero_smul, add_zero]
    have e2 : (h 1 (u.fst + (0 : ℝ) • Δt) - ε / 2) + (σu + 0 * (σw - σu)) *
        (ε + h 0 (u.fst + (0 : ℝ) • Δt) - h 1 (u.fst + (0 : ℝ) • Δt)) = u.snd := by
      rw [e1, zero_mul, add_zero, hσuδ]; ring
    rw [hP, show ((u.fst + (0 : ℝ) • Δt, (h 1 (u.fst + (0 : ℝ) • Δt) - ε / 2) +
        (σu + 0 * (σw - σu)) * (ε + h 0 (u.fst + (0 : ℝ) • Δt) - h 1 (u.fst + (0 : ℝ) • Δt))) :
          EuclideanSpace ℝ (Fin (n - 1)) × ℝ) = WithLp.ofLp u from Prod.ext e1 e2,
      WithLp.toLp_ofLp]
  have hP1 : P 1 = w := by
    have e1 : u.fst + (1 : ℝ) • Δt = w.fst := by rw [one_smul, hΔt]; abel
    have e2 : (h 1 (u.fst + (1 : ℝ) • Δt) - ε / 2) + (σu + 1 * (σw - σu)) *
        (ε + h 0 (u.fst + (1 : ℝ) • Δt) - h 1 (u.fst + (1 : ℝ) • Δt)) = w.snd := by
      rw [e1, show σu + 1 * (σw - σu) = σw by ring, hσwδ]; ring
    rw [hP, show ((u.fst + (1 : ℝ) • Δt, (h 1 (u.fst + (1 : ℝ) • Δt) - ε / 2) +
        (σu + 1 * (σw - σu)) * (ε + h 0 (u.fst + (1 : ℝ) • Δt) - h 1 (u.fst + (1 : ℝ) • Δt))) :
          EuclideanSpace ℝ (Fin (n - 1)) × ℝ) = WithLp.ofLp w from Prod.ext e1 e2,
      WithLp.toLp_ofLp]
  simp only [hP0, hP1] at hmain
  rw [hB, hΔt] at hmain
  exact hmain

/-- `section5_uh_gap_path_increment_chart` for points `x`, `y` of `E n`. -/
theorem section5_uh_gap_path_increment {n : ℕ} {R c₁ c₂ ε Λ L : ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hL : 0 ≤ L)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₁ : 0 ≤ c₁) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hseg : segment ℝ (Q (x - a)).fst (Q (y - a)).fst ⊆ Metric.ball 0 R)
    (hx₁ : -ε / 2 + h 1 (Q (x - a)).fst < (Q (x - a)).snd)
    (hx₂ : (Q (x - a)).snd < ε / 2 + h 0 (Q (x - a)).fst)
    (hy₁ : -ε / 2 + h 1 (Q (y - a)).fst < (Q (y - a)).snd)
    (hy₂ : (Q (y - a)).snd < ε / 2 + h 0 (Q (y - a)).fst)
    (hΛ : ∀ t ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst,
      ε + h 0 t - h 1 t ≤ Λ * (ε + h 0 (Q (x - a)).fst - h 1 (Q (x - a)).fst))
    (hv : ∀ z : EuclideanSpace ℝ (Fin n),
      (Q (z - a)).fst ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst →
      -ε / 2 + h 1 (Q (z - a)).fst < (Q (z - a)).snd →
      (Q (z - a)).snd < ε / 2 + h 0 (Q (z - a)).fst →
      DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖ ≤ L) :
    |v y - v x| ≤ L * ((1 + 3 * c₂) * ‖(Q (y - a)).fst - (Q (x - a)).fst‖ +
      Λ * (|(Q (y - a)).snd - (Q (x - a)).snd| +
        3 * c₂ * ‖(Q (y - a)).fst - (Q (x - a)).fst‖)) := by
  have hv' : ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      p.fst ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst →
      -ε / 2 + h 1 p.fst < p.snd → p.snd < ε / 2 + h 0 p.fst →
      DifferentiableAt ℝ v (a + Q.symm p) ∧ ‖fderiv ℝ v (a + Q.symm p)‖ ≤ L := by
    intro p hp1 hp2 hp3
    have e : Q (a + Q.symm p - a) = p := by
      rw [show a + Q.symm p - a = Q.symm p by abel, Q.apply_symm_apply]
    exact hv _ (by rwa [e]) (by rwa [e]) (by rwa [e])
  have hinc := section5_uh_gap_path_increment_chart hc₂ hε hL a Q hg hc₁ hseg hx₁ hx₂ hy₁ hy₂ hΛ
    hv'
  have ex : a + Q.symm (Q (x - a)) = x := by rw [Q.symm_apply_apply]; abel
  have ey : a + Q.symm (Q (y - a)) = y := by rw [Q.symm_apply_apply]; abel
  rwa [ex, ey] at hinc

end PaperFormalization.Internal
