module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

theorem dongli_c1beta_frontier_compact {d : ℕ} (Ω : dongli_O d)
    (hΩ : Bornology.IsBounded (Ω : Set (dongli_E d))) :
    IsCompact (frontier (Ω : Set (dongli_E d))) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem dongli_c1beta_ball_chart {d : ℕ} (Ω : dongli_O d) (x : dongli_E d)
    (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) (f ψ : dongli_E (d - 1) → ℝ)
    {ρ R : ℝ} (hR : R ≤ ρ) (heq : Set.EqOn f ψ (Metric.ball 0 ρ))
    (hchart : ∀ a t, ‖a‖ < ρ → |t| < ρ →
      (x + Q.symm (WithLp.toLp 2 (a, t)) ∈ (Ω : Set (dongli_E d)) ↔ f a < t)) :
    ∀ z ∈ Metric.ball x R,
      (z ∈ (Ω : Set (dongli_E d)) ↔ ψ (Q (z - x)).ofLp.1 < (Q (z - x)).ofLp.2) := by
  intro z hz
  have hn : ‖Q (z - x)‖ < ρ := by
    rw [Q.norm_map]
    exact (show ‖z - x‖ < R by simpa only [Metric.mem_ball, dist_eq_norm] using hz).trans_le hR
  have ha : ‖(Q (z - x)).ofLp.1‖ < ρ :=
    (WithLp.norm_fst_le (dongli_E (d - 1)) _).trans_lt hn
  have ht : |(Q (z - x)).ofLp.2| < ρ := by
    exact (WithLp.norm_snd_le (dongli_E (d - 1)) _).trans_lt hn
  have hc := hchart (Q (z - x)).ofLp.1 (Q (z - x)).ofLp.2 ha ht
  have hrecon : x + Q.symm (WithLp.toLp 2 ((Q (z - x)).ofLp.1,
      (Q (z - x)).ofLp.2)) = z := by
    simp only [Prod.mk.eta, WithLp.toLp_ofLp, Q.symm_apply_apply]
    abel
  rw [hrecon, heq (by simpa only [Metric.mem_ball, dist_zero_right] using ha)] at hc
  exact hc

/-- The frozen derivative Hölder condition bounds the slope on the entire local ball. -/
theorem dongli_c1beta_local_lipschitz {d : ℕ} (β : ℝ≥0) {r : ℝ}
    {f : dongli_E (d - 1) → ℝ} (hr : 0 < r)
    (hC1 : ContDiffOn ℝ 1 f (Metric.ball 0 r))
    (hH : MemHolder β
      (fun a : Metric.ball (0 : dongli_E (d - 1)) r => fderiv ℝ f a)) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball 0 r) := by
  obtain ⟨C, hC⟩ := hH
  let L : ℝ≥0 := Real.toNNReal (‖fderiv ℝ f 0‖ + (C : ℝ) * r ^ (β : ℝ))
  have hL : (L : ℝ) = ‖fderiv ℝ f 0‖ + (C : ℝ) * r ^ (β : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨L, (convex_ball (0 : dongli_E (d - 1)) r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun a ha => (hC1.contDiffAt (Metric.isOpen_ball.mem_nhds ha)).differentiableAt_one) ?_⟩
  intro a ha
  have hz : (0 : dongli_E (d - 1)) ∈ Metric.ball 0 r := by simpa using hr
  have hd : dist (⟨a, ha⟩ : Metric.ball (0 : dongli_E (d - 1)) r) ⟨0, hz⟩ ≤ r := by
    simpa only [Subtype.dist_eq, dist_zero_right] using (show ‖a‖ < r by simpa using ha).le
  have hc := hC.dist_le_of_le hd
  have hb : ‖fderiv ℝ f a‖ ≤ (L : ℝ) := by
    rw [hL]
    have hn := norm_le_norm_sub_add (fderiv ℝ f a) (fderiv ℝ f 0)
    rw [dist_eq_norm] at hc
    linarith only [hn, hc]
  exact_mod_cast hb

/-- Local extraction plus a global extension, directly from the frozen boundary predicate. -/
theorem dongli_c1beta_local_chart {d : ℕ} (β : ℝ≥0) (Ω : dongli_O d)
    (hΩ : Section2.section2_has_c1beta_boundary β Ω)
    (x : dongli_E d) (hx : x ∈ frontier (Ω : Set (dongli_E d))) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
    ∃ ψ : dongli_E (d - 1) → ℝ, ∃ L : ℝ≥0,
      ψ 0 = 0 ∧ LipschitzWith L ψ ∧
      ∀ a t, ‖a‖ < r → |t| < r →
        (x + Q.symm (WithLp.toLp 2 (a, t)) ∈ (Ω : Set (dongli_E d)) ↔ ψ a < t) := by
  exact (hΩ x hx).elim fun r hr => hr.2.elim fun Q hQ =>
    hQ.elim fun f hf => by
      obtain ⟨L, hL⟩ := dongli_c1beta_local_lipschitz β hr.1 hf.2.1 hf.2.2.1
      exact hL.extend_real.elim fun ψ hψ => by
        refine ⟨r, hr.1, Q, ψ, L, ?_, hψ.1, ?_⟩
        · rw [← hψ.2 (by simpa using hr.1)]
          exact hf.1
        · intro a t ha ht
          rw [← hψ.2 (by simpa only [Metric.mem_ball, dist_zero_right] using ha)]
          exact hf.2.2.2 a t ha ht

/-- Bounded frozen C¹,β domains have a uniform Lipschitz-domain chart radius. -/
theorem dongli_c1beta_lipschitz_domain {d : ℕ} (β : ℝ≥0) (Ω : dongli_O d)
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d)))
    (hΩ : Section2.section2_has_c1beta_boundary β Ω) :
    ∃ M R : ℝ, 1 ≤ M ∧ dongli_lipschitz_domain d M R Ω := by
  classical
  let B := frontier (Ω : Set (dongli_E d))
  have hlocal : ∀ x : B, ∃ r : ℝ, 0 < r ∧
      ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
      ∃ ψ : dongli_E (d - 1) → ℝ, ∃ L : ℝ≥0,
      LipschitzWith L ψ ∧ ∀ z ∈ Metric.ball (x : dongli_E d) r,
        (z ∈ (Ω : Set (dongli_E d)) ↔ ψ (Q (z - x)).ofLp.1 < (Q (z - x)).ofLp.2) := by
    intro x
    exact (dongli_c1beta_local_chart β Ω hΩ x x.2).elim fun r hr =>
      hr.2.elim fun Q hQ => hQ.elim fun ψ hψ => hψ.elim fun L hL =>
        ⟨r, hr.1, Q, ψ, L, hL.2.1,
          dongli_c1beta_ball_chart Ω x Q ψ ψ le_rfl (Set.eqOn_refl ..) hL.2.2⟩
  choose r hr Q ψ L hLip hchart using hlocal
  have hc : IsCompact B := dongli_c1beta_frontier_compact Ω hb
  have hcover : B ⊆ ⋃ i : B, Metric.ball (i : dongli_E d) (r i) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using hr ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun i : B => Metric.ball (i : dongli_E d) (r i)) (fun _ => Metric.isOpen_ball) hcover
  have hcover' : B ⊆ ⋃ i : {i : B // i ∈ s}, Metric.ball (i.1 : dongli_E d) (r i.1) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨R, hR, hballs⟩ := lebesgue_number_lemma_of_metric hc
    (fun _ => Metric.isOpen_ball) hcover'
  let A : ℝ≥0 := max 1 (s.sup L)
  have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (le_max_left 1 (s.sup L))
  refine ⟨A, R, hA, le_trans zero_le_one hA, hR, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hballs x hx
  let a := (Q i.1 (x - (i.1 : dongli_E d))).ofLp
  let g : dongli_E (d - 1) → ℝ := fun y => ψ i.1 (y + a.1) - a.2
  have hLi : L i.1 ≤ A :=
    (Finset.le_sup i.2).trans (le_max_right 1 (s.sup L))
  have hg : LipschitzWith (L i.1) g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u v
    simpa only [g, dist_sub_right, dist_add_right] using
      (hLip i.1).dist_le_mul (u + a.1) (v + a.1)
  refine ⟨Q i.1, g, ?_, ?_⟩
  · simpa only [Real.toNNReal_coe] using hg.weaken hLi
  · intro z hz
    have hcoord : Q i.1 (z - (i.1 : dongli_E d)) =
        Q i.1 (z - x) + Q i.1 (x - (i.1 : dongli_E d)) := by
      rw [← map_add]
      congr 1
      abel
    have hm := hchart i.1 z (hi hz)
    have hpair : (Q i.1 (z - (i.1 : dongli_E d))).ofLp =
        ((Q i.1 (z - x)).ofLp.1 + a.1, (Q i.1 (z - x)).ofLp.2 + a.2) := by
      rw [hcoord]
      apply Prod.ext <;>
        simp only [a, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd]
    rw [hpair] at hm
    change z ∈ (Ω : Set (dongli_E d)) ↔
      ψ i.1 ((Q i.1 (z - x)).ofLp.1 + a.1) - a.2 < (Q i.1 (z - x)).ofLp.2
    rw [sub_lt_iff_lt_add]
    exact hm
end PaperFormalization.Internal

end
