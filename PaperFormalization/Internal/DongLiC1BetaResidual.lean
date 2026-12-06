module

public import PaperFormalization.Internal.DongLiC1BetaLocal
public import PaperFormalization.Internal.DongLiC1BetaTaylor
public import PaperFormalization.Internal.DongLiC1BetaNormal

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

/-- Retain the original C¹,β graph and a global Lipschitz extension of it. -/
theorem dongli_c1beta_local_taylor_chart {d : ℕ} (β : ℝ≥0) (Ω : dongli_O d)
    (hΩ : Section2.section2_has_c1beta_boundary β Ω)
    (x : dongli_E d) (hx : x ∈ frontier (Ω : Set (dongli_E d))) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
    ∃ f ψ : dongli_E (d - 1) → ℝ, ∃ C L : ℝ≥0,
      (∀ a ∈ Metric.ball 0 r, DifferentiableAt ℝ f a) ∧
      HolderWith C β (fun a : Metric.ball (0 : dongli_E (d - 1)) r => fderiv ℝ f a) ∧
      LipschitzWith L ψ ∧ Set.EqOn f ψ (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball x r,
        (z ∈ (Ω : Set (dongli_E d)) ↔ ψ (Q (z - x)).ofLp.1 < (Q (z - x)).ofLp.2) := by
  exact (hΩ x hx).elim fun r hr => hr.2.elim fun Q hQ => hQ.elim fun f hf => by
    obtain ⟨C, hC⟩ := hf.2.2.1
    obtain ⟨L, hL⟩ := dongli_c1beta_local_lipschitz β hr.1 hf.2.1 ⟨C, hC⟩
    exact hL.extend_real.elim fun ψ hψ =>
      ⟨r, hr.1, Q, f, ψ, C, L,
        fun a ha => (hf.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds ha)).differentiableAt_one,
        hC, hψ.1, hψ.2, dongli_c1beta_ball_chart Ω x Q f ψ le_rfl hψ.2 hf.2.2.2⟩

/-- Uniform tangent-linear defining functions. No inverse graph construction is needed. -/
theorem dongli_c1beta_uniform_residual {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0)
    (Ω : dongli_O d) (hb : Bornology.IsBounded (Ω : Set (dongli_E d)))
    (hΩ : Section2.section2_has_c1beta_boundary β Ω) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ∀ x ∈ frontier (Ω : Set (dongli_E d)),
      ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d, ∃ g : dongli_E d → ℝ,
        g 0 = 0 ∧ ∀ w, ‖w‖ < ρ →
          (x + w ∈ (Ω : Set (dongli_E d)) ↔ g w < (Q w).ofLp.2) ∧
          |g w| ≤ K * ‖w‖ ^ (1 + (β : ℝ)) := by
  classical
  let B := frontier (Ω : Set (dongli_E d))
  have hlocal := fun x : B => dongli_c1beta_local_taylor_chart β Ω hΩ x x.2
  choose r hr Q f ψ C L hD hH hLip heq hchart using hlocal
  have hc : IsCompact B := dongli_c1beta_frontier_compact Ω hb
  have hcover : B ⊆ ⋃ i : B, Metric.ball (i : dongli_E d) (r i / 4) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using (by linarith [hr ⟨x, hx⟩] : 0 < r ⟨x, hx⟩ / 4)⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun i : B => Metric.ball (i : dongli_E d) (r i / 4)) (fun _ => Metric.isOpen_ball) hcover
  have hcover' : B ⊆ ⋃ i : {i : B // i ∈ s}, Metric.ball (i.1 : dongli_E d) (r i.1 / 4) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ, hballs⟩ := lebesgue_number_lemma_of_metric hc
    (fun _ => Metric.isOpen_ball) hcover'
  let K : ℝ≥0 := 1 + s.sup C
  have hK : (0 : ℝ) < K := by exact_mod_cast (by positivity : (0 : ℝ≥0) < K)
  refine ⟨K, ρ, hK, hρ, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hballs x hx
  have hxb : x ∈ Metric.ball (i.1 : dongli_E d) (r i.1 / 4) := hi (by simpa using hρ)
  have hxn : ‖Q i.1 (x - (i.1 : dongli_E d))‖ < r i.1 / 4 := by
    simpa only [LinearIsometryEquiv.norm_map, Metric.mem_ball, dist_eq_norm] using hxb
  let p := (Q i.1 (x - (i.1 : dongli_E d))).ofLp.1
  let t := (Q i.1 (x - (i.1 : dongli_E d))).ofLp.2
  have hpn : ‖p‖ < r i.1 / 4 := (WithLp.norm_fst_le _ _).trans_lt hxn
  have hpr : p ∈ Metric.ball 0 (r i.1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpn.trans (by linarith [hr i.1])
  have hfp : f i.1 p = t := by
    rw [heq i.1 hpr]
    exact dongli_c1beta_boundary_graph_eq Ω i.1 x (Q i.1) (ψ i.1) (hLip i.1).continuous
      (r i.1) hx (Metric.ball_subset_ball (by linarith [hr i.1]) hxb) (hchart i.1)
  obtain ⟨N, c, hc1, hn⟩ := dongli_c1beta_graph_normal_coordinates hd (Q i.1) (fderiv ℝ (f i.1) p)
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  let g : dongli_E d → ℝ := fun w =>
    (f i.1 (p + (Q i.1 w).ofLp.1) - f i.1 p - (fderiv ℝ (f i.1) p) (Q i.1 w).ofLp.1) / c
  refine ⟨N, g, ?_, ?_⟩
  · simp [g]
  · intro w hw
    have hzw : x + w ∈ Metric.ball x ρ := by simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hw
    have hzb := hi hzw
    have hzn : ‖Q i.1 (x + w - (i.1 : dongli_E d))‖ < r i.1 / 4 := by
      simpa only [LinearIsometryEquiv.norm_map, Metric.mem_ball, dist_eq_norm] using hzb
    have hcoords : Q i.1 (x + w - (i.1 : dongli_E d)) = Q i.1 (x - (i.1 : dongli_E d)) + Q i.1 w := by
      rw [← map_add]
      congr 1
      abel
    have hpair : (Q i.1 (x + w - (i.1 : dongli_E d))).ofLp =
        (p + (Q i.1 w).ofLp.1, t + (Q i.1 w).ofLp.2) := by
      rw [hcoords]
      apply Prod.ext <;>
        simp only [p, t, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd]
    have han : ‖p + (Q i.1 w).ofLp.1‖ < r i.1 / 4 := by
      have hh : ‖(Q i.1 (x + w - (i.1 : dongli_E d))).ofLp.1‖ < r i.1 / 4 := by
        simpa only [WithLp.ofLp_fst] using
          (WithLp.norm_fst_le (dongli_E (d - 1)) _).trans_lt hzn
      rw [hpair] at hh
      exact hh
    have hmargin : ‖(p + (Q i.1 w).ofLp.1) - p‖ + ‖p‖ < r i.1 := by
      have hh := norm_sub_le (p + (Q i.1 w).ofLp.1) p
      linarith only [hh, han, hpn, hr i.1]
    have hTaylor := dongli_c1beta_taylor_remainder β (C i.1) (hD i.1) (hH i.1)
      p (p + (Q i.1 w).ofLp.1) hmargin
    simp only [add_sub_cancel_left] at hTaylor
    have hhorizontal : ‖(Q i.1 w).ofLp.1‖ ≤ ‖w‖ := by
      simpa only [WithLp.ofLp_fst, LinearIsometryEquiv.norm_map] using WithLp.norm_fst_le (dongli_E (d - 1)) (Q i.1 w)
    have hCi : (C i.1 : ℝ) ≤ K := by
      exact_mod_cast (Finset.le_sup i.2).trans (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ 1))
    constructor
    · have hm := hchart i.1 (x + w) (Metric.ball_subset_ball (by linarith [hr i.1]) hzb)
      have har : p + (Q i.1 w).ofLp.1 ∈ Metric.ball 0 (r i.1) := by
        simpa only [Metric.mem_ball, dist_zero_right] using han.trans (by linarith [hr i.1])
      rw [hpair, ← heq i.1 har] at hm
      change x + w ∈ (Ω : Set (dongli_E d)) ↔ g w < (N w).ofLp.2
      rw [hm]
      dsimp only [g]
      rw [div_lt_iff₀ hcpos]
      have hh := hn w
      dsimp only [p, t] at hfp ⊢
      constructor <;> intro h <;> linarith only [h, hh, hfp]
    · dsimp only [g]
      rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
      calc
        _ ≤ (C i.1 : ℝ) * ‖(Q i.1 w).ofLp.1‖ ^ (1 + (β : ℝ)) := hTaylor
        _ ≤ (K : ℝ) * ‖w‖ ^ (1 + (β : ℝ)) :=
          mul_le_mul hCi (Real.rpow_le_rpow (norm_nonneg _) hhorizontal (by positivity))
            (by positivity) (by positivity)
        _ ≤ ((K : ℝ) * ‖w‖ ^ (1 + (β : ℝ))) * c :=
          le_mul_of_one_le_right (by positivity) hc1
end PaperFormalization.Internal

end
