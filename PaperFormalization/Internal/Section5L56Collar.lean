module

public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Frozen.Section4C2Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Lemma 5.6: upper collar

Proof of `section5_l56_face_collar_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_l56_face_collar : section5_l56_face_collar_statement := by
  intro n σ B a v hBo hchart R p hpc hpf t₀ ht₀
  set c : EuclideanSpace ℝ (Fin n) := a + v with hc
  have hDe : (fun x : EuclideanSpace ℝ (Fin n) => a + x + v) = ⇑(Homeomorph.addRight c) := by
    funext x; simp only [Homeomorph.coe_addRight, hc]; abel
  rw [hDe] at hpf ⊢
  have hfr : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      p t ∈ (Homeomorph.addRight c) '' frontier B := by
    intro t ht
    rw [(Homeomorph.addRight c).image_frontier]; exact hpf t ht
  have hb := hfr t₀ ht₀
  obtain ⟨x₀, hx₀, hx₀b⟩ := hb
  have hx₀b' : x₀ + c = p t₀ := hx₀b
  obtain ⟨r, hr, Qx, q, hq0, -, hiff⟩ := hchart x₀ hx₀
  have hqc : ContinuousAt q.val 0 :=
    q.property.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δq, hδq, hq⟩ := Metric.continuousAt_iff.1 hqc (r / 4) (by linarith)
  have hpc0 : ContinuousAt p t₀ := hpc.continuousAt (Metric.isOpen_ball.mem_nhds ht₀)
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r / 2 ∧ r' ≤ δq :=
    ⟨min (r / 2) δq, lt_min (by linarith) hδq, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δp, hδp, hp⟩ := Metric.continuousAt_iff.1 hpc0 r' hr'.1
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball t₀ ht₀
  let ν : EuclideanSpace ℝ (Fin n) := Qx.symm (WithLp.toLp 2 (0, (1 : ℝ)))
  have hν : ‖ν‖ = 1 := by
    simp only [ν, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]; simp
  -- chart coordinates
  let F : EuclideanSpace ℝ (Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    fun w => Qx (w - x₀)
  have hFc : Continuous F := Qx.continuous.comp (continuous_id.sub continuous_const)
  have hFw : ∀ w : EuclideanSpace ℝ (Fin n),
      w = x₀ + Qx.symm (WithLp.toLp 2 ((F w).fst, (F w).snd)) := by
    intro w
    have : WithLp.toLp 2 ((F w).fst, (F w).snd) = F w := rfl
    rw [this]; simp [F]
  have hmem : ∀ w : EuclideanSpace ℝ (Fin n), ‖(F w).fst‖ < r → |(F w).snd| < r →
      (w ∈ B ↔ q.val (F w).fst < (F w).snd) := by
    intro w h1 h2
    have := hiff (F w).fst (F w).snd h1 h2
    rw [← hFw w] at this; exact this
  refine ⟨ν, hν, min (min δp (r / 4)) ρ₀, lt_min (lt_min hδp (by linarith)) hρ₀,
    fun t ht => hsub (Metric.ball_subset_ball (min_le_right _ _) ht), ?_⟩
  intro t ht s hs0 hs
  have htρ : dist t t₀ < min (min δp (r / 4)) ρ₀ := ht
  have hsr : s < r / 4 := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hdt : dist t t₀ < δp := lt_of_lt_of_le htρ ((min_le_left _ _).trans (min_le_left _ _))
  have hpt : dist (p t) (p t₀) < r' := hp hdt
  have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
    hsub (Metric.ball_subset_ball (min_le_right _ _) ht)
  have hFn : ‖F (p t - c)‖ < r' := by
    simp only [F, LinearIsometryEquiv.norm_map]
    have : p t - c - x₀ = p t - p t₀ := by rw [← hx₀b']; abel
    rw [this, ← dist_eq_norm]; exact hpt
  have hY : ‖(F (p t - c)).fst‖ < r' := lt_of_le_of_lt (F (p t - c)).norm_fst_le hFn
  have hZ : |(F (p t - c)).snd| < r' := by
    rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (F (p t - c)).norm_snd_le hFn
  have hwf : p t - c ∈ frontier B := by
    obtain ⟨y, hy, hyt⟩ := hfr t htR
    have : y = p t - c := by rw [← hyt]; simp [Homeomorph.coe_addRight]
    rw [← this]; exact hy
  rw [hBo.frontier_eq] at hwf
  have hr_lt : r' < r := by linarith [hr'.2.1]
  have h1 : ‖(F (p t - c)).fst‖ < r := hY.trans hr_lt
  have h2 : |(F (p t - c)).snd| < r := hZ.trans hr_lt
  have hnotB : ¬ ((F (p t - c)).snd > q.val (F (p t - c)).fst) := by
    intro hgt
    exact hwf.2 ((hmem _ h1 h2).2 hgt)
  have hle : (F (p t - c)).snd ≤ q.val (F (p t - c)).fst := not_lt.1 hnotB
  have hge : q.val (F (p t - c)).fst ≤ (F (p t - c)).snd := by
    by_contra hlt
    push Not at hlt
    have hcl := hwf.1
    have hfc : Continuous fun w' => (F w').fst := by fun_prop
    have hsc : Continuous fun w' => (F w').snd := by fun_prop
    have hqa : ContinuousAt q.val (F (p t - c)).fst :=
      q.property.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))
    have hq' : ContinuousAt (fun w' => q.val (F w').fst) (p t - c) := ContinuousAt.comp (f := fun w' => (F w').fst) hqa hfc.continuousAt
    have e1 : ∀ᶠ w' in 𝓝 (p t - c), ‖F w'‖ < r :=
      hFc.norm.continuousAt.eventually_lt continuousAt_const (hFn.trans hr_lt)
    have e2 : ∀ᶠ w' in 𝓝 (p t - c), (F w').snd < q.val (F w').fst :=
      hsc.continuousAt.eventually_lt hq' hlt
    have hev : ∀ᶠ w' in 𝓝 (p t - c), w' ∉ B := by
      filter_upwards [e1, e2] with w' h1' h2' hwB
      have a1 : ‖(F w').fst‖ < r := lt_of_le_of_lt (F w').norm_fst_le h1'
      have a2 : |(F w').snd| < r := by
        rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (F w').norm_snd_le h1'
      have := (hmem w' a1 a2).1 hwB
      linarith
    exact (mem_closure_iff_frequently.1 hcl) hev
  have heq : (F (p t - c)).snd = q.val (F (p t - c)).fst := le_antisymm hle hge
  have hqY : |q.val (F (p t - c)).fst| < r / 4 := by
    have := hq (show dist (F (p t - c)).fst 0 < δq by
      rw [dist_zero_right]; exact lt_of_lt_of_le hY hr'.2.2)
    rw [Real.dist_eq, hq0, sub_zero] at this; exact this
  refine ⟨p t + s • ν - c, ?_, by simp [Homeomorph.coe_addRight]⟩
  have hF' : F (p t + s • ν - c) = F (p t - c) + s • WithLp.toLp 2 (0, (1 : ℝ)) := by
    have e : p t + s • ν - c - x₀ = (p t - c - x₀) + s • ν := by abel
    show Qx (p t + s • ν - c - x₀) = Qx (p t - c - x₀) + s • WithLp.toLp 2 (0, (1 : ℝ))
    rw [e, map_add, map_smul]
    simp [ν]
  have hfs : (F (p t + s • ν - c)).fst = (F (p t - c)).fst := by rw [hF']; simp
  have hss : (F (p t + s • ν - c)).snd = (F (p t - c)).snd + s := by rw [hF']; simp
  have b1 : ‖(F (p t + s • ν - c)).fst‖ < r := by rw [hfs]; exact h1
  have b2 : |(F (p t + s • ν - c)).snd| < r := by
    rw [hss, heq]
    have := abs_add_le (q.val (F (p t - c)).fst) s
    rw [abs_of_pos hs0] at this
    linarith
  rw [hmem _ b1 b2, hfs, hss, heq]
  linarith

end PaperFormalization.Internal

end
