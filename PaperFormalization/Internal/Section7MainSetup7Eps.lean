module

public import PaperFormalization.Internal.Section7MainStatementsSetup
public import PaperFormalization.Internal.Section7MainSetup7Reduced
public import PaperFormalization.Internal.Section7MainSetup7Avg

/-! # Theorem 1.2, setup step: the conclusion at a fixed gap `ε`

Given the setup core output at `ε` for the fixed frame `Q` and graphs `h` (`R₀ = 1/2`), the Theorem 3.1 gradient
bound and the GT 8.11 vertical bound: the reduced package on `ball 0 (3/16)` for `V = ` the fibre average of the
`C¹` representative, `b = bT`, κ = 1. The fibre link and the Step-3 sign come from one point of each fibre where
the continuous fibre function attains its average (`section7_setup7_avg`), and the pointwise sign bound at that point
(`x₁ = t₁` in the frame). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff BigOperators
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_setup7_eps {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : 1 ≤ γ)
    (k : Fin 2 → ℝ) (hL7 : linear_lower_statement) (hSIGN : t7_pointwise_linear_statement)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)) (hQ : t7_frame n hn Q)
    (hh : t7_graphs n (1 / 2) h) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgeom : Section3.section3_graph_geometry (1 / 2) c₁ c₂ (fun i => (h i).val))
    (hnorm : ∀ i, Section4.section4C2HolderNorm (1 / 2) (h i) = ENNReal.ofReal (M i))
    (hlift : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      Q x = WithLp.toLp 2 (t, z) ↔ x = t7Lift n t z)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : (β : ℝ) ≤ 1) (K Kg Cv C : ℝ) (hK : 0 ≤ K) (hKg : 1 ≤ Kg)
    (hCv : 0 < Cv) (hCdef : C = 1 + K + K * (Cv * K + (1 + M 0 + 2 * M 1) * Kg * K + Kg * K + 1))
    (ε : ℝ) (hε : 0 < ε) (hε64 : ε < 1 / 64)
    (hWU : Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2) ⊆ t7U n hn ε)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1)))
    (hsol : t7Sol n hn γ k ε u)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiffOn ℝ 1 v (t7U n hn ε))
    (hvae : v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (w : ↥(Sobolev.h1_subspace W))
    (Vc : EuclideanSpace ℝ (Fin n) → ℝ) (bT s : EuclideanSpace ℝ (Fin (n - 1)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2))
    (hVc : ContDiffOn ℝ 1 Vc (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVcw : Vc =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVcK : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |Vc x| ≤ K)
    (hvV : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), v x = Vc x + inner ℝ bT (Q x).fst)
    (hbT : ‖bT‖ ≤ K) (hs : ‖s‖ ≤ K)
    (hpkg : t7_l56_package n hn (1 / 2) 1 γ ε β K zero_lt_one hγ hε 0 Q h W w s)
    (hc1 : γ = 1 → bT = 0 ∧ (∑ i, 1 / (1 + k i)) ≤ s (t7j1 n hn))
    (hc2 : 1 < γ → s = 0 ∧ bT (t7j1 n hn) ≤ 0)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2 / 2),
      ‖fderiv ℝ Vc x‖ ≤ Kg * K * (ε + ‖(Q (x - 0)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    (hvert : ∀ x ∈ Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (3 * (1 / 2) / 8),
      |fderiv ℝ Vc x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ Cv * K) :
    ∃ (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1))),
      t7_reduced_pkg n hn (3 / 16) ε γ C β 1 s b V hε hγ ∧ ‖b‖ ≤ C ∧ ‖s‖ ≤ C ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16), ∃ z : ℝ,
        |z| < ε / 2 + t7hgr ‖t‖ ∧ v (t7Lift n t z) = V t + inner ℝ b t) ∧
      (γ = 1 → b = 0 ∧ (∑ i, 1 / (1 + k i)) ≤ s (t7j1 n hn)) ∧
      (1 < γ → s = 0 ∧ b (t7j1 n hn) ≤ 0) := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hW' : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorW 0 Q ε (1 / 2) h := hW
  obtain ⟨hmem, hct, hcz⟩ := section7_setup7_fibre_cont hn hε hR hc₁ hc₂ h hgeom 0 Q _ hW' Vc
    hVc.continuousOn
  obtain ⟨hcont, havg⟩ := section7_setup7_avg hε (Metric.ball 0 (1 / 2))
    (fun t z => Vc (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z))))) hct hcz
    (fun t ht z hz => hVcK _ (hmem t ht z hz))
  obtain ⟨vb, F, G, hvbV, hvbred, hFG⟩ := section7_setup7_reduced hn hγ hε hε64 β K Kg Cv C hK hKg
    hCv M hM hCdef c₁ c₂ hc₁ hc₂ Q h hh hgeom hnorm W hW w Vc hVc hVcw hVcK hgrad hvert s hpkg
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  have hKC := (section7_setup7_C_pos hK hKg hCv
    (by linarith [hM 0, hM 1] : (0 : ℝ) ≤ 1 + M 0 + 2 * M 1)).2
  rw [← hCdef] at hKC
  have hSg := (hSIGN hL7 n hn γ hγ1 k ε u (by linarith) hsol).1 v hv.continuousOn hvae
  -- one point of each fibre where `V ∘ X` equals its average
  have hpt : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (3 / 16),
      ∃ (x : EuclideanSpace ℝ (Fin n)) (ζ : ℝ), x = t7Lift n t ζ ∧ |ζ| < ε / 2 + t7hgr ‖t‖ ∧
        x ∈ t7U n hn ε ∧ x (t7i1 n hn) = t (t7j1 n hn) ∧
        v x = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε,
          Vc (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z))))) + inner ℝ bT t := by
    intro t ht
    have ht2 := hsub ht
    obtain ⟨z, hz, hzeq⟩ := (havg t ht2).2
    have hxW := hmem t ht2 z hz
    have hQx : Q (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z)))) =
        WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
          (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)) := by
      rw [← section4FlatteningMap_eq_anchorX]
      simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]
    have hxg : section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z))) ∈
        Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2) := by
      rw [← hW]; exact hxW
    have hxU := hWU hxg
    obtain ⟨-, -, hlo, hhi, -⟩ := hxg
    rw [sub_zero, hQx] at hlo hhi
    change -ε / 2 + (h 1).val t < -ε / 2 + (h 1).val t +
      (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε) at hlo
    change -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε) <
      ε / 2 + (h 0).val t at hhi
    have h0t : (h 0).val t = t7hgr ‖t‖ := (hh 0 t ht2).trans (ite_eq_left rfl)
    have h1t : (h 1).val t = -t7hgr ‖t‖ := (hh 1 t ht2).trans (ite_eq_right (by decide))
    rw [h0t, h1t] at hlo hhi
    refine ⟨_, _, (hlift _ t _).1 hQx, ?_, hxU, ?_, ?_⟩
    · rw [h0t, h1t]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have hf := ((hQ (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z))))).2
        (t7j1 n hn)).symm
      rw [hQx] at hf
      exact hf
    · rw [hvV _ hxW, hQx]
      exact congrArg (· + inner ℝ bT t) hzeq
  refine ⟨fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε,
      Vc (section4FlatteningAnchorX ε h 0 Q (Q.symm (WithLp.toLp 2 (t, z)))),
    s, bT, ?_, hbT.trans hKC, hs.trans hKC, ?_, hc1, hc2⟩
  · unfold t7_reduced_pkg
    refine ⟨by norm_num, hK.trans hKC, NNReal.coe_pos.2 hβ0, hβ1, hcont.mono hsub,
      fun t ht => (havg t (hsub ht)).1.trans hKC, ⟨vb, F, G, hvbV, hvbred, hFG⟩, ?_⟩
    intro t ht
    obtain ⟨x, ζ, -, -, hxU, hx1, hvx⟩ := hpt t ht
    have hS := hSg x hxU
    rw [hx1, hvx] at hS
    try dsimp only
    rcases le_total 0 (t (t7j1 n hn)) with h0 | h0
    · exact mul_nonneg (by linarith [hS.1 h0]) h0
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hS.2 h0]) h0
  · intro t ht
    obtain ⟨x, ζ, hxL, hζ, -, -, hvx⟩ := hpt t ht
    exact ⟨ζ, hζ, by rw [← hxL]; exact hvx⟩

end PaperFormalization.Internal

end
