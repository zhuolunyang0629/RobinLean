module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Separated regularity, helpers: monotonicity of the frozen norms, flux bounds, constants, frontier in a ball

Abstract lemmas for `section2_separated_local_regularity`: the frozen sup norm and Hölder
seminorm are monotone in the set (so the frozen `C¹,β` character survives a smaller radius and a
larger bound), real bounds for the conormal flux `-γ⁻¹(a - b)`, the patch constants, and the
frontier of the plus phase inside a ball that misses `∂Ω` and the other inclusion. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The supremum norm is monotone in the set (any normed codomain). -/
theorem section2_sep_reg_supNorm_mono {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) (f : EuclideanSpace ℝ (Fin d) → F) :
    section3SupNorm S f ≤ section3SupNorm T f := by
  unfold section3SupNorm
  exact iSup_le fun x => le_iSup_of_le (⟨x.1, hST x.2⟩ : T) le_rfl

/-- The Hölder seminorm is monotone in the set (any codomain). -/
theorem section2_sep_reg_holder_mono {d : ℕ} {F : Type*} [PseudoEMetricSpace F] (β : ℝ≥0)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) (f : EuclideanSpace ℝ (Fin d) → F) :
    section3HolderSeminorm β S f ≤ section3HolderSeminorm β T f := by
  unfold section3HolderSeminorm eHolderNorm
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  intro x y
  exact hC ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩

/-- The frozen `C¹,β` character survives a smaller radius and a larger bound. -/
theorem section2_sep_reg_character_mono {n : ℕ} {β : ℝ≥0} {r M r' M' : ℝ} {W : 𝒪 n}
    (h : section2_c1beta_boundary_character β r M W) (hr' : 0 < r') (hrr : r' ≤ r)
    (hMM : M ≤ M') : section2_c1beta_boundary_character β r' M' W := by
  obtain ⟨-, hM, hch⟩ := h
  refine ⟨hr', hM.trans_le hMM, fun x hx => ?_⟩
  obtain ⟨Q, f, hf0, hfC, hfb, hg⟩ := hch x hx
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r' ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball hrr
  refine ⟨Q, f, hf0, hfC.mono hsub, ?_,
    fun y t hy ht => hg y t (hy.trans_le hrr) (ht.trans_le hrr)⟩
  refine le_trans ?_ (hfb.trans (ENNReal.ofReal_le_ofReal hMM))
  exact add_le_add (add_le_add (section2_sep_reg_supNorm_mono hsub f)
    (section2_sep_reg_supNorm_mono hsub (fderiv ℝ f)))
    (section2_sep_reg_holder_mono β hsub (fderiv ℝ f))

/-- Real all-pairs bound from a bound on the frozen seminorm. -/
theorem section2_sep_reg_semi_extract {n : ℕ} (β : ℝ≥0) (S : Set (𝔼 n)) (f : 𝔼 n → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (h : section3HolderSeminorm β S f ≤ ENNReal.ofReal M) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * dist x y ^ (β : ℝ) := by
  have h2 := (section3HolderSeminorm_le_iff_all_pairs β S f M hM).1 h
  intro x hx y hy
  have h3 := h2 ⟨x, hx⟩ ⟨y, hy⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg, ← ENNReal.ofReal_mul hM] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.rpow_nonneg dist_nonneg _))).1 h3

/-- Pointwise bound of the conormal flux `-γ⁻¹ (a - b)`. -/
theorem section2_sep_reg_q_abs {γ a b A Φ : ℝ} (hγ : 0 < γ) (ha : |a| ≤ A) (hb : |b| ≤ Φ) :
    |-γ⁻¹ * (a - b)| ≤ γ⁻¹ * (A + Φ) := by
  have hγi : 0 < γ⁻¹ := inv_pos.2 hγ
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  have hab : |a - b| ≤ A + Φ := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_neg, abs_of_pos hγi]
  exact mul_le_mul_of_nonneg_left hab hγi.le

/-- Hölder quotient bound of the conormal flux `-γ⁻¹ (a - b)`. -/
theorem section2_sep_reg_q_holder {γ a b c d A B₀ t : ℝ} (hγ : 0 < γ) (hac : |a - c| ≤ A * t)
    (hbd : |b - d| ≤ B₀ * t) :
    |-γ⁻¹ * (a - b) - -γ⁻¹ * (c - d)| ≤ γ⁻¹ * (A + B₀) * t := by
  have hγi : 0 < γ⁻¹ := inv_pos.2 hγ
  have he : -γ⁻¹ * (a - b) - -γ⁻¹ * (c - d) = -γ⁻¹ * ((a - c) - (b - d)) := by ring
  have h1 := abs_le.1 hac
  have h2 := abs_le.1 hbd
  have hab : |(a - c) - (b - d)| ≤ A * t + B₀ * t := abs_le.2 ⟨by linarith, by linarith⟩
  rw [he, abs_mul, abs_neg, abs_of_pos hγi]
  calc γ⁻¹ * |(a - c) - (b - d)| ≤ γ⁻¹ * (A * t + B₀ * t) :=
        mul_le_mul_of_nonneg_left hab hγi.le
    _ = γ⁻¹ * (A + B₀) * t := by ring

/-- Congruence of the flux integrand (stated abstractly, so that no rewriting inside trace terms
is needed). -/
theorem section2_sep_reg_mul_congr (γ : ℝ) {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b')
    (hc : c = c') : (-γ⁻¹ * (a - b)) * c = (-γ⁻¹ * (a' - b')) * c' := by
  rw [ha, hb, hc]

/-- `ofReal a * e = ofReal (a * Φ)` when `e = ofReal Φ`. -/
theorem section2_sep_reg_ofReal_mul {a Φ : ℝ} (ha : 0 ≤ a) {e : ℝ≥0∞}
    (he : e = ENNReal.ofReal Φ) : ENNReal.ofReal a * e = ENNReal.ofReal (a * Φ) := by
  rw [he, ENNReal.ofReal_mul ha]

/-- The constant of a boundary patch: `C_V (Φ + N)` with `N` from the flux bound. -/
theorem section2_sep_reg_near_const {CV C₀ CT γ γ₀ κ Φ K : ℝ} (hCV : 0 ≤ CV) (hC₀ : 0 ≤ C₀)
    (hCT : 0 ≤ CT) (hγ₀ : 0 < γ₀) (hγ₀γ : γ₀ ≤ γ) (hκ : 0 < κ) (hΦ : 0 ≤ Φ)
    (hK : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) ≤ K) :
    CV * (Φ + (γ⁻¹ * (C₀ * Φ + Φ) + γ⁻¹ * (C₀ * Φ + CT / κ * Φ))) ≤
      K * (1 + 1 / κ) * Φ := by
  have hg : γ⁻¹ ≤ γ₀⁻¹ := by
    have h := div_le_div_of_nonneg_left (zero_le_one' ℝ) hγ₀ hγ₀γ
    simpa [one_div] using h
  have hγ0i : 0 ≤ γ₀⁻¹ := inv_nonneg.2 hγ₀.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / κ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hCTk : CT / κ = CT * t := by rw [ht]; ring
  rw [← ht]
  have h1 : γ⁻¹ * (2 * C₀ + 1) ≤ γ₀⁻¹ * (2 * C₀ + 1) :=
    mul_le_mul_of_nonneg_right hg (by linarith)
  have h2 : γ⁻¹ * CT * t ≤ γ₀⁻¹ * CT * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hCT) ht0
  have h3 : 0 ≤ γ₀⁻¹ * (2 * C₀ + 1) * t := mul_nonneg (mul_nonneg hγ0i (by linarith)) ht0
  have h4 : 0 ≤ γ₀⁻¹ * CT := mul_nonneg hγ0i hCT
  have hXY : 1 + γ⁻¹ * (2 * C₀ + 1) + γ⁻¹ * CT * t ≤
      (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) * (1 + t) := by
    have e : (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) * (1 + t) = 1 + t + γ₀⁻¹ * (2 * C₀ + 1) +
        γ₀⁻¹ * CT + γ₀⁻¹ * (2 * C₀ + 1) * t + γ₀⁻¹ * CT * t := by ring
    rw [e]
    linarith
  have eL : CV * (Φ + (γ⁻¹ * (C₀ * Φ + Φ) + γ⁻¹ * (C₀ * Φ + CT / κ * Φ))) =
      CV * Φ * (1 + γ⁻¹ * (2 * C₀ + 1) + γ⁻¹ * CT * t) := by
    rw [hCTk]; ring
  have hKt : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) * (1 + t) ≤ K * (1 + t) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  rw [eL]
  calc CV * Φ * (1 + γ⁻¹ * (2 * C₀ + 1) + γ⁻¹ * CT * t) ≤
        CV * Φ * ((1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) * (1 + t)) :=
        mul_le_mul_of_nonneg_left hXY (mul_nonneg hCV hΦ)
    _ = CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) * (1 + t) * Φ := by ring
    _ ≤ K * (1 + t) * Φ := mul_le_mul_of_nonneg_right hKt hΦ

/-- The constant of an interior patch. -/
theorem section2_sep_reg_far_const {C₂ K κ Φ : ℝ} (hK : C₂ ≤ K) (hC₂ : 0 ≤ C₂) (hκ : 0 < κ)
    (hΦ : 0 ≤ Φ) : C₂ * Φ ≤ K * (1 + 1 / κ) * Φ := by
  have ht : 0 ≤ 1 / κ := by positivity
  have hK0 : 0 ≤ K := hC₂.trans hK
  refine mul_le_mul_of_nonneg_right ?_ hΦ
  calc C₂ ≤ K := hK
    _ = K * 1 := (mul_one K).symm
    _ ≤ K * (1 + 1 / κ) := mul_le_mul_of_nonneg_left (by linarith) hK0

/-- Inside a ball contained in `Ω` and missing the closure of the other inclusion, the frontier
of the plus phase is the frontier of `Dᵢ`. -/
theorem section2_sep_reg_frontier_ball {n : ℕ} (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n) (i : Fin 2)
    (hin : frontier (D i : Set (𝔼 n)) ⊆
      frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hout : frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ⊆
      frontier (Ω : Set (𝔼 n)) ∪ (frontier (D 0 : Set (𝔼 n)) ∪ frontier (D 1 : Set (𝔼 n))))
    (W : Set (𝔼 n)) (hWΩ : W ⊆ Ω)
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint W (closure (D l : Set (𝔼 n)))) :
    frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ W =
      frontier (D i : Set (𝔼 n)) ∩ W := by
  ext x
  constructor
  · rintro ⟨hx, hxW⟩
    refine ⟨?_, hxW⟩
    have key : ∀ l : Fin 2, x ∈ frontier (D l : Set (𝔼 n)) → x ∈ frontier (D i : Set (𝔼 n)) := by
      intro l hl
      by_cases hli : l = i
      · rw [← hli]; exact hl
      · exact absurd (frontier_subset_closure hl) (Set.disjoint_left.1 (hdisj l hli) hxW)
    rcases hout hx with h | h | h
    · rw [Ω.isOpen.frontier_eq] at h
      exact absurd (hWΩ hxW) h.2
    · exact key 0 h
    · exact key 1 h
  · rintro ⟨hx, hxW⟩
    exact ⟨hin hx, hxW⟩

end PaperFormalization.Internal

end
