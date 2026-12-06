module

public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section5UHGlobalLocalGeom
import PaperFormalization.Internal.GapDomainBasic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# One-sidedness of the outer phase along the gap faces

Near a closure point of the full gap over the open chart ball, a Lipschitz open set containing
the gap and missing both faces coincides with the gap: its local Lipschitz chart is a
preconnected parametrised region which the two faces cannot separate.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal

namespace PaperFormalization.Internal

section Side

variable {n : ℕ}

/-- One-sidedness of the outer phase at a closure point of the gap: near any such point over the
open chart ball, the outer phase coincides with the gap (via a Lipschitz chart of the outer phase). -/
theorem section5UH_gap_one_sided (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUl : PaperFormalization.Geometry.has_lipschitz_boundary U) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R))
    (hWU : section3GapSet univ a Q ε R h 0 R ⊆ U)
    (hgraph : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, x ∉ (U : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ closure (section3GapSet univ a Q ε R h 0 R))
    (hpR : ‖(Q (p - a)).fst‖ < R) :
    ∃ N ∈ 𝓝 p, N ∩ (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ section3GapSet univ a Q ε R h 0 R := by
  set Wg := section3GapSet univ a Q ε R h 0 R with hWg
  have hWo : IsOpen Wg := section3_gap_set_isOpen a Q ε R h hh
  by_cases hpU : p ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
  · exact ⟨Wg, hWo.mem_nhds (section5UH_closure_gap_mem a Q ε R h hh _ hgraph hp hpU hpR),
      fun x hx => hx.1⟩
  have hpfr : p ∈ frontier (U : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [U.isOpen.frontier_eq]
    exact ⟨closure_mono hWU hp, hpU⟩
  obtain ⟨r, hr, Q', φ, hφ0, K, hK, hiff⟩ := hUl p hpfr
  have hρpos : 0 < (R - ‖(Q (p - a)).fst‖) / 2 := by linarith
  set r₁ := min r ((R - ‖(Q (p - a)).fst‖) / 2) with hr₁def
  have hr₁ : 0 < r₁ := lt_min hr hρpos
  have hr₁r : r₁ ≤ r := min_le_left _ _
  have hr₁ρ : r₁ ≤ (R - ‖(Q (p - a)).fst‖) / 2 := min_le_right _ _
  have hK0 : (0 : ℝ) ≤ K := K.2
  set r₂ := r₁ / (2 * ((K : ℝ) + 1)) with hr₂def
  have hK1 : 0 < 2 * ((K : ℝ) + 1) := by positivity
  have hr₂ : 0 < r₂ := div_pos hr₁ hK1
  have hr₂r₁ : r₂ < r₁ := by
    rw [hr₂def, div_lt_iff₀ hK1]; nlinarith
  have hKr₂ : (K : ℝ) * r₂ < r₁ / 2 := by
    rw [hr₂def, mul_div_assoc', div_lt_div_iff₀ hK1 (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  -- the Lipschitz graph stays in the middle of the cylinder
  have hφb : ∀ z : EuclideanSpace ℝ (Fin (n - 1)), ‖z‖ < r₂ → |φ z| < r₁ / 2 := by
    intro z hz
    have hzr : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
      rw [mem_ball_zero_iff]; linarith
    have h0r : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r :=
      mem_ball_self hr
    have := hK.dist_le_mul z hzr 0 h0r
    rw [hφ0, Real.dist_eq, sub_zero, dist_zero_right] at this
    calc |φ z| ≤ K * ‖z‖ := this
      _ ≤ K * r₂ := mul_le_mul_of_nonneg_left hz.le hK0
      _ < r₁ / 2 := hKr₂
  have hφc : ContinuousOn φ (ball 0 r₂) :=
    hK.continuousOn.mono (ball_subset_ball (by linarith))
  -- the cylinder
  let C' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖(Q' (x - p)).fst‖ < r₂ ∧ |(Q' (x - p)).snd| < r₁}
  have hC'o : IsOpen C' := by
    have hp1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q' (x - p)).fst :=
      (WithLp.continuous_fst 2 _ _).comp (Q'.continuous.comp (continuous_id.sub continuous_const))
    have hp2 : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q' (x - p)).snd :=
      (WithLp.continuous_snd 2 _ _).comp (Q'.continuous.comp (continuous_id.sub continuous_const))
    exact (isOpen_lt (continuous_norm.comp hp1) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hp2) continuous_const)
  have hpC' : p ∈ C' := by
    simp only [C', Set.mem_ofPred_eq, sub_self, map_zero, WithLp.zero_fst, WithLp.zero_snd,
      norm_zero, abs_zero]
    exact ⟨hr₂, hr₁⟩
  -- parametrisation of the outer phase inside the cylinder
  let F : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin n) := fun q =>
    p + Q'.symm (WithLp.toLp 2 (q.1, φ q.1 + q.2 * (r₁ - φ q.1)))
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin (n - 1)), ∀ τ : ℝ,
      Q' (p + Q'.symm (WithLp.toLp 2 (z, τ)) - p) = WithLp.toLp 2 (z, τ) := by
    intro z τ
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hL : (U : Set (EuclideanSpace ℝ (Fin n))) ∩ C' =
      F '' (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₂ ×ˢ Ioo (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨hxU, hxC⟩
      set z := (Q' (x - p)).fst
      set τ := (Q' (x - p)).snd
      have hx_eq : x = p + Q'.symm (WithLp.toLp 2 (z, τ)) := by
        have : WithLp.toLp 2 (z, τ) = Q' (x - p) := rfl
        rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
      have hzr : ‖z‖ < r := lt_of_lt_of_le hxC.1 (hr₂r₁.le.trans hr₁r)
      have hτr : |τ| < r := lt_of_lt_of_le hxC.2 hr₁r
      have hlt : φ z < τ := (hiff z τ hzr hτr).1 (by rw [← hx_eq]; exact hxU)
      have hφz := hφb z hxC.1
      have hτlt : τ < r₁ := (abs_lt.1 hxC.2).2
      have hden : 0 < r₁ - φ z := by linarith [(abs_lt.1 hφz).2]
      refine ⟨(z, (τ - φ z) / (r₁ - φ z)), ⟨mem_ball_zero_iff.2 hxC.1, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hden
      · show (τ - φ z) / (r₁ - φ z) < 1
        rw [div_lt_one hden]; linarith
      · have hτeq : φ z + (τ - φ z) / (r₁ - φ z) * (r₁ - φ z) = τ := by
          rw [div_mul_cancel₀ _ hden.ne']
          ring
        simp only [F, hτeq]
        exact hx_eq.symm
    · rintro ⟨⟨z, l⟩, ⟨hz, hl0, hl1⟩, rfl⟩
      have hz' : ‖z‖ < r₂ := mem_ball_zero_iff.1 hz
      have hφz := abs_lt.1 (hφb z hz')
      have hden : 0 < r₁ - φ z := by linarith
      have hlo : φ z < φ z + l * (r₁ - φ z) := by nlinarith
      have hhi : φ z + l * (r₁ - φ z) < r₁ := by nlinarith
      have habs : |φ z + l * (r₁ - φ z)| < r₁ := abs_lt.2 ⟨by linarith, hhi⟩
      refine ⟨?_, ?_⟩
      · exact (hiff z _ (lt_of_lt_of_le hz' (hr₂r₁.le.trans hr₁r))
          (lt_of_lt_of_le habs hr₁r)).2 hlo
      · simp only [C', F, Set.mem_ofPred_eq, hcoord, WithLp.toLp_fst, WithLp.toLp_snd]
        exact ⟨hz', habs⟩
  have hLconn : IsPreconnected ((U : Set (EuclideanSpace ℝ (Fin n))) ∩ C') := by
    rw [hL]
    refine (((convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₂).prod
      (convex_Ioo (0 : ℝ) 1)).isPreconnected).image F ?_
    have h1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => φ q.1)
        (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₂ ×ˢ Ioo (0 : ℝ) 1) :=
      hφc.comp continuous_fst.continuousOn (fun q hq => hq.1)
    have h2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
        (q.1, φ q.1 + q.2 * (r₁ - φ q.1)))
        (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r₂ ×ˢ Ioo (0 : ℝ) 1) :=
      continuous_fst.continuousOn.prodMk
        (h1.add (continuous_snd.continuousOn.mul (continuousOn_const.sub h1)))
    exact continuousOn_const.add
      ((Q'.symm.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous).comp_continuousOn h2)
  -- the partition by the two faces
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖(Q (x - a)).fst‖ < R ∧ ε / 2 + h 0 (Q (x - a)).fst < (Q (x - a)).snd} ∪
      {x | ‖(Q (x - a)).fst‖ < R ∧ (Q (x - a)).snd < -ε / 2 + h 1 (Q (x - a)).fst}
  have hOo : IsOpen O :=
    (section5UH_isOpen_above a Q R (ε / 2) (hh 0)).union (section5UH_isOpen_below a Q R (-ε / 2) (hh 1))
  have hdisj : Disjoint Wg O := by
    rw [Set.disjoint_left]
    intro x hxW hxO
    simp only [hWg, section3GapSet, Set.mem_ofPred_eq] at hxW
    rcases hxO with hxO | hxO
    · linarith [hxW.2.2.2.1, hxO.2]
    · linarith [hxW.2.2.1, hxO.2]
  have hcover : (U : Set (EuclideanSpace ℝ (Fin n))) ∩ C' ⊆ Wg ∪ O := by
    rintro x ⟨hxU, hxC⟩
    have hxp : ‖x - p‖ < 2 * r₁ := by
      have h1 := section5UH_norm_le_fst_add_snd (Q' (x - p))
      rw [LinearIsometryEquiv.norm_map] at h1
      have := hxC.1
      have := hxC.2
      rw [Real.norm_eq_abs] at h1
      linarith
    have hxR : ‖(Q (x - a)).fst‖ < R := by
      have hlin : (Q (x - a)).fst = (Q (p - a)).fst + (Q (x - p)).fst := by
        rw [← WithLp.add_fst, ← map_add]
        congr 2
        abel
      have h2 : ‖(Q (x - p)).fst‖ ≤ ‖x - p‖ := by
        have := WithLp.norm_fst_le (x := Q (x - p))
        rwa [LinearIsometryEquiv.norm_map] at this
      rw [hlin]
      calc ‖(Q (p - a)).fst + (Q (x - p)).fst‖ ≤ ‖(Q (p - a)).fst‖ + ‖(Q (x - p)).fst‖ :=
            norm_add_le _ _
        _ < R := by linarith
    rcases lt_trichotomy (Q (x - a)).snd (ε / 2 + h 0 (Q (x - a)).fst) with h0 | h0 | h0
    · rcases lt_trichotomy (Q (x - a)).snd (-ε / 2 + h 1 (Q (x - a)).fst) with h1 | h1 | h1
      · exact Or.inr (Or.inr ⟨hxR, h1⟩)
      · exact absurd hxU (hgraph 1 x ⟨hxR, by simpa using h1⟩)
      · left
        simp only [hWg, section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero]
        exact ⟨hxR, h1, h0, hxR⟩
    · exact absurd hxU (hgraph 0 x ⟨hxR, by simpa using h0⟩)
    · exact Or.inr (Or.inl ⟨hxR, h0⟩)
  have hne : ((U : Set (EuclideanSpace ℝ (Fin n))) ∩ C' ∩ Wg).Nonempty := by
    obtain ⟨q, hqC, hqW⟩ := mem_closure_iff.1 hp C' hC'o hpC'
    exact ⟨q, ⟨hWU hqW, hqC⟩, hqW⟩
  have hsub := hLconn.subset_left_of_subset_union hWo hOo hdisj hcover hne
  exact ⟨C', hC'o.mem_nhds hpC', fun x hx => hsub ⟨hx.2, hx.1⟩⟩

end Side

end PaperFormalization.Internal

end
