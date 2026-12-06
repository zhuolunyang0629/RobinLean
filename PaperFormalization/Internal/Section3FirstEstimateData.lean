module

public import PaperFormalization.Internal.Section3AffineDataAux
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Internal.Section3NormUtil
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Set

/-! # Section 3 first estimate: data, norm congruences and gap-patch facts

Finite Hölder norm of the normalized data, congruence of the frozen norms on a set, the rescaled data
size `D` of the Neumann form, and elementary facts about the gap patches and the base slab. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

theorem section3_first_estimate_supNorm_congr {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3SupNorm S f = section3SupNorm S g := by
  unfold section3SupNorm
  exact iSup_congr fun x => by rw [hfg x x.2]

theorem section3_first_estimate_holderSeminorm_congr {d : ℕ} {F : Type*} [PseudoEMetricSpace F]
    (β : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3HolderSeminorm β S f = section3HolderSeminorm β S g := by
  unfold section3HolderSeminorm
  congr 1
  funext x
  exact hfg x x.2

theorem section3_first_estimate_holderNorm_congr {d : ℕ} (β : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ x ∈ S, f x = g x) : section3HolderNorm β S f = section3HolderNorm β S g := by
  unfold section3HolderNorm
  rw [section3_first_estimate_supNorm_congr hfg, section3_first_estimate_holderSeminorm_congr β hfg]

/-- All-pairs bounds give the frozen seminorm bound (normed values). -/
theorem section3_first_estimate_holderSeminorm_le_of_pairs {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → F) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ (β : ℝ)) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M := by
  rw [section3HolderSeminorm_le_iff_all_pairs β S f M hM]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.edist_eq, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β), ← ENNReal.ofReal_mul hM]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, dist_eq_norm]
  exact hf x hx y hy

/-- A frozen seminorm bound gives all-pairs bounds (normed values). -/
theorem section3_first_estimate_pairs_of_holderSeminorm_le {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → F) (M : ℝ) (hM : 0 ≤ M)
    (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal M) :
    ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have hw := (section3HolderSeminorm_le_iff_holderWith β S f M hM).mp hf
  have hd := hw.dist_le (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hd
  exact hd

/-- The clipped gap patches of `W = gap(0, R)` are the unclipped ones. -/
theorem section3_first_estimate_gapSet_eq {n : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (s : ℝ) : section3GapSet W a Q ε R h ξ s = section3GapSet Set.univ a Q ε R h ξ s := by
  ext x
  simp only [section3GapSet, hW, Set.mem_setOf_eq, Set.mem_univ, true_and, sub_zero]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3, h1⟩, h1, h2, h3, h4⟩

/-- The normalized data `g̃ᵢ` have finite Hölder norm on `ball 0 R`. -/
theorem section3_first_estimate_gt_holderNorm_lt_top {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ1 : β < 1) {R c₁ c₂ : ℝ} (hR : 0 < R) (hc₂ : 0 < c₂)
    {h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hgH : ∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (⊤ : ℝ≥0∞))
    (ε γ A₀ B₀ : ℝ) (hγ : 0 ≤ γ) (i : Fin 2) :
    section3HolderNorm β (Metric.ball 0 R) (fun t => g i t - B₀ -
      A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) <
      (⊤ : ℝ≥0∞) := by
  set gt : EuclideanSpace ℝ (Fin d) → ℝ := fun t => g i t - B₀ -
      A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) with hgt
  obtain ⟨_, hsemi⟩ := (section3HolderNorm_lt_top_iff β _ _).mp (hgH i)
  set a : ℝ := (section3HolderSeminorm β (Metric.ball 0 R) (g i)).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hpairs := section3_first_estimate_pairs_of_holderSeminorm_le β _ (g i) a ha0
    (ENNReal.ofReal_toReal hsemi.ne).ge
  set L : ℝ := (1 + γ) * |A₀| * c₂ with hL
  have hL0 : 0 ≤ L := by positivity
  have hinc : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |gt t - gt t'| ≤ a * ‖t - t'‖ ^ (β : ℝ) + L * ‖t - t'‖ := by
    intro t ht t' ht'
    have h1 := section3_affine_data_corr_sub_le hg hc₂ g ε γ A₀ B₀ hγ i ht ht'
    have h2 := hpairs t ht t' ht'
    rw [Real.norm_eq_abs] at h2
    simp only [hgt]
    linarith
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  set K : ℝ := a * R ^ (β : ℝ) + L * R + |gt 0| with hK
  have hK0 : 0 ≤ K := by positivity
  have hsup : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖gt t‖ ≤ K := by
    intro t ht
    have ht' : ‖t‖ < R := by simpa using ht
    have h1 := hinc t ht 0 h0
    rw [sub_zero] at h1
    have h2 : ‖t‖ ^ (β : ℝ) ≤ R ^ (β : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) ht'.le (NNReal.coe_nonneg β)
    have h3 : a * ‖t‖ ^ (β : ℝ) ≤ a * R ^ (β : ℝ) := mul_le_mul_of_nonneg_left h2 ha0
    have h4 : L * ‖t‖ ≤ L * R := mul_le_mul_of_nonneg_left ht'.le hL0
    rw [Real.norm_eq_abs]
    have h5 : |gt t| ≤ |gt t - gt 0| + |gt 0| := by
      have := abs_add_le (gt t - gt 0) (gt 0)
      simpa using this
    linarith
  have hloc : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, dist t t' < 1 →
      ‖gt t - gt t'‖ ≤ (a + L) * dist t t' ^ (β : ℝ) := by
    intro t ht t' ht' hdist
    rw [dist_eq_norm] at hdist ⊢
    have h1 := hinc t ht t' ht'
    have h2 : ‖t - t'‖ ≤ ‖t - t'‖ ^ (β : ℝ) :=
      Real.self_le_rpow_of_le_one (norm_nonneg (t - t')) hdist.le
        (show (β : ℝ) ≤ 1 by exact_mod_cast hβ1.le)
    rw [Real.norm_eq_abs]
    nlinarith
  have hsemi' := section3_holder_patch d ℝ β hβ0 hβ1.le (Metric.ball 0 R) gt 1 (a + L) K
    one_pos (by positivity) hK0 hsup hloc
  have hsup' : section3SupNorm (Metric.ball 0 R) gt ≤ ENNReal.ofReal K :=
    (section3SupNorm_le_iff _ gt K hK0).mpr hsup
  rw [section3HolderNorm_lt_top_iff]
  exact ⟨lt_of_le_of_lt hsup' ENNReal.ofReal_lt_top, lt_of_le_of_lt hsemi' ENNReal.ofReal_lt_top⟩

/-- Membership in a gap patch: tangential position and vertical bound. -/
theorem section3_first_estimate_gap_mem {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin (n - 1))} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ s) :
    (Q (x - a)).fst ∈ Metric.ball ξ s ∧
      |(Q (x - a)).snd| ≤ ε / 2 + |h 0 (Q (x - a)).fst| + |h 1 (Q (x - a)).fst| := by
  obtain ⟨-, -, hlo, hup, hξ⟩ := hx
  refine ⟨by rwa [Metric.mem_ball, dist_eq_norm], abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [neg_abs_le (h 1 (Q (x - a)).fst), abs_nonneg (h 0 (Q (x - a)).fst)]
  · linarith [le_abs_self (h 0 (Q (x - a)).fst), abs_nonneg (h 1 (Q (x - a)).fst)]

/-- Gap patches lie in `W = gap(0, R)`. -/
theorem section3_first_estimate_gap_subset {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    section3GapSet Set.univ a Q ε R h ξ s ⊆ W := by
  rintro x ⟨-, ht, hlo, hup, -⟩
  rw [hW]
  exact ⟨Set.mem_univ _, ht, hlo, hup, by rwa [sub_zero]⟩

/-- Gap patches are monotone in the tangential radius. -/
theorem section3_first_estimate_gap_mono {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {s s' : ℝ} (hss : s ≤ s') :
    section3GapSet Set.univ a Q ε R h ξ s ⊆ section3GapSet Set.univ a Q ε R h ξ s' := by
  rintro x ⟨hU, ht, hlo, hup, hξ⟩
  exact ⟨hU, ht, hlo, hup, hξ.trans_le hss⟩

/-- The base slab `{‖z'‖ < ρ, |zₙ| < r}` is open and contains `0` for `ρ, r > 0`. -/
theorem section3_first_estimate_slab {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < r} ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ {z : EuclideanSpace ℝ (Fin n) | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < r} := by
  constructor
  · have h1 : IsOpen {z : EuclideanSpace ℝ (Fin n) | ‖(Q z).fst‖ < ρ} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin n) | |(Q z).snd| < r} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  · simp only [Set.mem_setOf_eq, map_zero]
    exact ⟨by simpa using hρ, by simpa using hr⟩

/-- A finite seminorm on `T` gives a finite seminorm on any `S ⊆ T`. -/
theorem section3_first_estimate_holderSeminorm_lt_top_of_subset {d : ℕ} (β : ℝ≥0)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : section3HolderSeminorm β T f < (⊤ : ℝ≥0∞)) :
    section3HolderSeminorm β S f < (⊤ : ℝ≥0∞) := by
  have hpairs := section3_first_estimate_pairs_of_holderSeminorm_le β T f _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hf.ne).ge
  exact lt_of_le_of_lt (section3_first_estimate_holderSeminorm_le_of_pairs β S f _
    ENNReal.toReal_nonneg fun x hx y hy => hpairs x (hST hx) y (hST hy)) ENNReal.ofReal_lt_top

end PaperFormalization.Internal

end
