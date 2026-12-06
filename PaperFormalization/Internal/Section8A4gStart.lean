module

public import PaperFormalization.Internal.Section8A4gGlobal
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHPatchAmplitude
public import PaperFormalization.Internal.Section5GapScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 8, the two gradient bounds of the variable Theorem 3.1

Variable analogue of `section5_tg_grad_start`, with the variable Theorem 3.1 (as a hypothesis, through
`section8_a4g_s3_global`) in place of Theorem 3.1. The first estimate gives `|∇V| ≤ Kg K (ε+|t|²)^{-1/2}` on
`Ω_{R/2}`; the second estimate, with the mean replaced by any constant and the vertical derivative bounded on the
doubled patch, gives the improved gradient at a centre. The constants do not depend on `Γ`, `ε`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5 PaperFormalization.Internal.A52

theorem section8_a4g_grad_start (hD : section3_dong27_laminate_statement)
    (hT31 : s8_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ R c₁ c₂ : ℝ) (θ : ℝ≥0)
    (hR : 0 < R) (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Kg : ℝ, 1 ≤ Kg ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
    ∀ (a : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    Section3.section3_graph_geometry R c₁ c₂ h →
    ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
    ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
      (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
    s8FaceBonding R γ₀ Λ Γ →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
    (∀ i, g i 0 = 0) →
    (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
    (∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    (∀ x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2), ∀ c m s : ℝ, 0 ≤ m → 0 ≤ s →
      section3AverageL2 (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) (fun x => V x - c) ≤ ENNReal.ofReal m →
      (∀ x ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
          (2 * section3Scale ε (Q (x₀ - a)).fst),
        |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤
          s) →
      ∀ y ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst (section3Scale ε (Q (x₀ - a)).fst),
        ‖fderiv ℝ V y‖ ≤ C₂ * (2 * m + section3Scale ε (Q (x₀ - a)).fst ^ (θ : ℝ) * (2 * K) +
          section3Scale ε (Q (x₀ - a)).fst * s) / section3Scale ε (Q (x₀ - a)).fst) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hA1⟩ := section8_a4g_s3_global hD hT31 n hn θ hθ hθ1 γ₀ Λ R c₁ c₂
    hγ₀ hR hc₁ hc₂
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = max 1 (4 * C₁ * (1 + 2 * max 1 R)) := ⟨_, rfl⟩
  have hKg1 : 1 ≤ Kg := by rw [hKg]; exact le_max_left _ _
  have hKgC : 4 * C₁ * (1 + 2 * max 1 R) ≤ Kg := by rw [hKg]; exact le_max_right _ _
  refine ⟨Kg, hKg1, C₂, hC₂, ?_⟩
  intro ε hε hεR4 hεR16 a Q h hgeom W hb hl hW Γ g u V K hK hbond hsol hV hVu hVbd hg0 hgθ
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hgapW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ s =
        section3GapSet Set.univ a Q ε R h ξ s :=
    fun ξ s => section5_ts_gapSet_W hW ξ s
  have hNsubW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet Set.univ a Q ε R h ξ s ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ s; rw [← hgapW ξ s]; exact section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) :=
    fun i => (hgeom.1 i).2.2.continuousOn
  have hNopen : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      IsOpen (section3GapSet Set.univ a Q ε R h ξ s) :=
    fun ξ s => section5_uh_gap_set_isOpen a Q ε R h hhc ξ s
  have hA1x := hA1 ε hε hεR4 a Q h hgeom W hb hl hW Γ g u V hbond
    (fun i => lt_of_le_of_lt (hgθ i) ENNReal.ofReal_lt_top) hsol hV hVu
  have hleg : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst ≤ R := by
    intro x₀ hx₀
    have hξ : ‖(Q (x₀ - a)).fst‖ ≤ R / 2 := by
      have := hx₀.2.2.2.2; rw [sub_zero] at this; exact this.le
    exact (section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16 hξ).le
  -- the first estimate at every legal centre
  have hcentre : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ∀ m : ℝ, 0 ≤ m →
      section3AverageL2 (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) V ≤ ENNReal.ofReal m →
      ∀ y ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst),
      ‖fderiv ℝ V y‖ ≤ C₁ * (m + section3Scale ε (Q (x₀ - a)).fst ^ (θ : ℝ) * (2 * K)) /
        section3Scale ε (Q (x₀ - a)).fst := by
    intro x₀ hx₀ m hm havg y hy
    have hx₀W : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2) := by
      rw [hgapW]; exact hx₀
    obtain ⟨hL1, -⟩ := hA1x x₀ hx₀W (hleg x₀ hx₀)
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hsubN₂ : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
          (W : Set (EuclideanSpace ℝ (Fin n))) :=
      section5_sg_gapSet_subset _ _ _ _ _ _ _ _
    refine section5_ts_grad_of_s3 hr hC₁.le hm (by positivity) (by positivity) hL1 ?_
      (section5_ts_J_zero g hg0 _) (section5_ts_G_le hK g hgθ _ _) y (by rw [hgapW]; exact hy)
    rw [section5_ts_avgL2_congr (hgapW _ _) (g := V) ?_]
    · exact havg
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubN₂ hVu] with x hx
      rw [hg0 0, hg0 1, ← hx]; simp
  -- the gradient bound `‖∇V‖ ≤ Kg K (ε + |t|²)^{-1/2}` on the half gap
  have hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hr : 0 < section3Scale ε (Q (x - a)).fst := by unfold section3Scale; positivity
    have hmeas := (hNopen (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)).measurableSet
    have havg : section3AverageL2 (section3GapSet Set.univ a Q ε R h
        (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)) V ≤ ENNReal.ofReal K :=
      section5_ts_avgL2_le _ V K ((hV.continuousOn.mono (hNsubW _ _)).aestronglyMeasurable hmeas)
        ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun y hy => hVbd y (hNsubW _ _ hy)))
    have hxN : x ∈ section3GapSet Set.univ a Q ε R h (Q (x - a)).fst
        (section3Scale ε (Q (x - a)).fst) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
    have h1 := hcentre x hx K hK havg x hxN
    have hrR : section3Scale ε (Q (x - a)).fst ≤ R := by
      linarith [norm_nonneg (Q (x - a)).fst, hleg x hx]
    have h2 := section5_ts_grad_arith (r := section3Scale ε (Q (x - a)).fst) hC₁.le hK
      (by positivity) hθ1' (by positivity : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2) rfl hrR h1
    calc ‖fderiv ℝ V x‖ ≤ 4 * C₁ * (1 + 2 * max 1 R) * K *
          (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by gcongr
  refine ⟨hgrad, ?_⟩
  -- the second estimate, with the mean replaced by any constant `c`
  intro x₀ hx₀ c m s hm hs havg hsN y hy
  have hx₀W : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2) := by
    rw [hgapW]; exact hx₀
  obtain ⟨-, hL2⟩ := hA1x x₀ hx₀W (hleg x₀ hx₀)
  have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
  have hx₀N₂ : x₀ ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (2 * section3Scale ε (Q (x₀ - a)).fst) :=
    ⟨trivial, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2.1, by rw [sub_self, norm_zero]; positivity⟩
  have hmeas := (hNopen (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)).measurableSet
  have hN₂0 : volume (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (2 * section3Scale ε (Q (x₀ - a)).fst)) ≠ 0 :=
    (hNopen _ _).measure_ne_zero volume ⟨x₀, hx₀N₂⟩
  have hN₂top : volume (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (2 * section3Scale ε (Q (x₀ - a)).fst)) ≠ ∞ :=
    ((hb.subset (hNsubW _ _)).measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (2 * section3Scale ε (Q (x₀ - a)).fst))) := isFiniteMeasure_restrict.2 hN₂top
  have hVmem : MemLp V 2 (volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (2 * section3Scale ε (Q (x₀ - a)).fst))) :=
    MemLp.of_bound ((hV.continuousOn.mono (hNsubW _ _)).aestronglyMeasurable hmeas) K
      ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]; exact hVbd y (hNsubW _ _ hy)))
  have hae : (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))]
      V := by
    have hae0 : V =ᵐ[volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (hNsubW _ _) hVu
    exact hae0.symm
  have havg' : section3AverageL2 (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
      (fun x => (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x -
        section3Mean (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
          (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
          (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)) ≤ ENNReal.ofReal (2 * m) := by
    rw [hgapW]
    exact section5_tg_avgL2_mean_ae hN₂0 hN₂top hae c m hVmem havg
  have hsup : section3SupNorm (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
      (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2
        ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ≤ ENNReal.ofReal s := by
    rw [hgapW]; exact section5_tg_supNorm_le hsN
  exact section5_tg_grad_of_s3 hr hC₂.le (by positivity) (by positivity : (0 : ℝ) ≤ 2 * K)
    (by positivity) hs hL2 havg' (section5_ts_J_zero g hg0 _) (section5_ts_G_le hK g hgθ _ _)
    hsup y (by rw [hgapW]; exact hy)

end PaperFormalization.Internal
