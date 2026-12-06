module

public import PaperFormalization.Internal.Section2SepHolderStatement
import PaperFormalization.Internal.Section2SepHolder
import PaperFormalization.Internal.Section2SepHolderPoint
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2SepHolderTransfer
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section5QGProof
import PaperFormalization.Internal.Section5QGLemmas
import PaperFormalization.Internal.Section5UHBridgeBoundary
import PaperFormalization.Internal.Section5UHBridgePlacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # `thick_gap_plus_phase_of_inputs`, conditional on GT 8.36, Dong–Li 2.6 and Evans–Morrey

The quarter-gap patch lemma (`section5_thick_gap_patch`) with `η' = min(η, 1)`: near points get a
frontier point `x₀` of one inclusion; clearance `> 1` and the gap `≥ ε` give `B(x₀, η') ⊆ Ω` away from
the other inclusion, so the separated Hölder estimate at `r = η'/4` applies; far points get a ball
`B(x, min(η'/16, R₀/2)) ⊆ U` and the interior estimate. The reference shapes are `C¹,β`, the placement
data are available, and `‖φ‖∞ ≤ sup |f|`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Near a frontier point of one inclusion the clearance and the gap give a ball of radius `η' ≤ 1`,
`η' ≤ ε`, inside `Ω` and away from the other inclusion. -/
theorem section2_thick_gap_big_ball {n : ℕ} (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n) (ε η' : ℝ)
    (hη' : 0 < η') (hη'1 : η' ≤ 1) (hη'ε : η' ≤ ε)
    (hclear1 : ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (hgapv : ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y)
    (i : Fin 2) (x₀ : 𝔼 n) (hx₀ : x₀ ∈ frontier (D i : Set (𝔼 n)))
    (hx₀Ω : x₀ ∈ (Ω : Set (𝔼 n))) :
    Metric.ball x₀ η' ⊆ (Ω : Set (𝔼 n)) ∧
      ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ η') (closure (D l : Set (𝔼 n))) := by
  obtain ⟨ρ, hρ1, hρ⟩ := hclear1
  have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hx₀c : x₀ ∈ closure ((D 0 : Set (𝔼 n)) ∪ D 1) :=
    closure_mono (hDsub i) (frontier_subset_closure hx₀)
  have hcl := section5_qg_closure_dist _ _ ρ hρ
  refine ⟨section5_qg_ball_subset _ Ω.isOpen hx₀Ω hη' fun y hy =>
    by linarith [hcl x₀ hx₀c y (subset_closure hy)], ?_⟩
  have hgcl := section5_qg_closure_dist _ _ ε hgapv
  have key : ∀ j l : Fin 2, l ≠ j → ∀ p ∈ closure (D j : Set (𝔼 n)),
      ∀ q ∈ closure (D l : Set (𝔼 n)), ε ≤ dist q p :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h,
        fun _ p hp q hq => by rw [dist_comm]; exact hgcl p hp q hq⟩,
      Fin.forall_fin_two.2 ⟨fun _ p hp q hq => hgcl q hq p hp, fun h => absurd rfl h⟩⟩
  intro l hl
  refine Set.disjoint_left.2 fun y hy hyl => ?_
  rw [Metric.mem_ball] at hy
  have hd := key i l hl x₀ (frontier_subset_closure hx₀) y hyl
  linarith

/-- `thick_gap_plus_phase_statement`, conditional on GT 8.36, Dong–Li 2.6 and Evans–Morrey. -/
theorem thick_gap_plus_phase_of_inputs : thick_gap_plus_phase_of_inputs_statement := by
  intro hGT hE1 hE2 n hn σ hσ hσ1 μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hBb hBc hB2 Ω hΩb hΩc hΩ11 hΩL
    γ₀ hγ₀ η hη β hβ0 hβσ
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ hσ1
  have hBβ : ∀ i, section2_has_c1beta_boundary β (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ β hβ1.le (B i) (hB2 i)
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = min η 1 := ⟨_, rfl⟩
  have hη' : 0 < η' := hη'def ▸ lt_min hη one_pos
  have hη'1 : η' ≤ 1 := hη'def ▸ min_le_right _ _
  have hη'η : η' ≤ η := hη'def ▸ min_le_left _ _
  obtain ⟨CS, hCS, hSEP⟩ := section2_separated_local_holder hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ B
    hBb hBc hBβ (η' / 4) (by linarith)
  obtain ⟨ρ₂, hρ₂def⟩ : ∃ ρ₂ : ℝ, ρ₂ = min (η' / 16) (R₀ / 2) := ⟨_, rfl⟩
  have hρ₂ : 0 < ρ₂ := hρ₂def ▸ lt_min (by linarith) (by linarith)
  obtain ⟨CV, hCV, hV⟩ := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (ρ₂ / 2) (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min (η' / 8) (ρ₂ / 2) := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ lt_min (by linarith) (by linarith)
  have hs1 : s ≤ η' / 8 := hsdef ▸ min_le_left _ _
  have hs2 : s ≤ ρ₂ / 2 := hsdef ▸ min_le_right _ _
  have hsβ : 0 < s ^ (β : ℝ) := Real.rpow_pos_of_pos hs _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CS + CV * (1 + (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ))) := ⟨_, rfl⟩
  have hpow : 0 ≤ (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hK1 : CS ≤ K := by rw [hK]; exact le_add_of_nonneg_right (mul_nonneg hCV.le (by linarith))
  have hK2 : CV * (1 + (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ))) ≤ K := by
    rw [hK]; exact le_add_of_nonneg_left hCS.le
  have hK0 : 0 ≤ K := hCS.le.trans hK1
  have hCpos : 0 < K + (K + 2 * K / s ^ (β : ℝ)) + 1 := by
    have : 0 ≤ 2 * K / s ^ (β : ℝ) := div_nonneg (by linarith) hsβ.le
    linarith
  refine ⟨K + (K + 2 * K / s ^ (β : ℝ)) + 1, hCpos, ?_⟩
  intro γ hγ hγ₀γ Q h c₂ hc₂ hgraphs hnorms hquad hcontact hfaces ε hε hthick a D hpl hDL hDin
    hclear hclear1 hgapv U hgapchart k hk hklow
  dsimp only
  intro φ f hf hf11 u hsol
  have hUo : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  obtain ⟨hDc, hDfaces, -⟩ := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D
    hBc hfaces hpl
  obtain ⟨w, hwC, hwae⟩ := section2_sep_holder_c1_rep hGT β hβ0 hβ1 hsol
  refine ⟨w, hwC, hwae, ?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (section5_ess_sup_le_sup n Ω φ f hf))
  by_cases hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal = Φ := ⟨_, rfl⟩
  have hΦ : 0 ≤ Φ := hΦdef ▸ ENNReal.toReal_nonneg
  have hΦe : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := by rw [← hΦdef, ENNReal.ofReal_toReal hfin]
  have hpl' : ∀ i, (D i : Set (𝔼 n)) = (fun x => x + (a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ''
      (B i : Set (𝔼 n)) := by
    intro i
    rw [hpl i]
    congr 1
    funext x
    abel
  have hSEP' := hSEP _ D hpl' Ω hΩb hΩL hDL hDin hclear hΩc hDc ⟨ε, hε, hgapv⟩ γ hγ hγ₀γ k hk φ u
    hsol
  have hne : ((D 0 : Set (𝔼 n)) ∪ D 1).Nonempty := (hDc 0).nonempty.mono Set.subset_union_left
  have hQG := section5_thick_gap_patch n R₀ η' ε hR₀ hη' hη'1 (hη'η.trans hthick) Q
    (fun i => (h i).val) a Ω D hDin hclear1 hgapv hne
    (fun i => (hgraphs.1 i).2.2.continuousOn) (fun i => (hDfaces i).trans frontier_subset_closure)
    hgapchart
  have hGU : Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) ⊆ U :=
    fun x hx => hx.1
  have hpt : ∀ x ∈ Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4),
      |w x| ≤ K * Φ ∧ ∀ y ∈ Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4),
      dist x y < s → |w x - w y| ≤ K * Φ * dist x y ^ (β : ℝ) := by
    intro x hx
    rcases hQG x hx with ⟨-, i, x₀, hx₀, hxx₀, hb2, -⟩ | ⟨-, hxU⟩
    · have hx₀Ω : x₀ ∈ (Ω : Set (𝔼 n)) := hb2 (Metric.mem_ball_self (by linarith))
      obtain ⟨hbΩ, hbd⟩ := section2_thick_gap_big_ball Ω D ε η' hη' hη'1 (hη'η.trans hthick)
        hclear1 hgapv i x₀ hx₀ hx₀Ω
      rw [show η' = 4 * (η' / 4) by ring] at hbΩ hbd
      obtain ⟨v, hvC, hvae, hvb⟩ := hSEP' i x₀ hx₀ hbΩ hbd
      have hT := section2_sep_holder_transfer_ennreal β _ (hUo.inter Metric.isOpen_ball) w v _
        (hwC.continuousOn.mono Set.inter_subset_left) hvC.continuousOn
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwae) hvae CS hCS.le _ hfin hvb
      rw [hΦdef] at hT
      obtain ⟨hvs, hvh⟩ := hT
      have hxP : x ∈ U ∩ Metric.ball x₀ (η' / 4) :=
        ⟨hGU hx, by rw [Metric.mem_ball]; linarith⟩
      have hCSK : CS * Φ ≤ K * Φ := mul_le_mul_of_nonneg_right hK1 hΦ
      refine ⟨(hvs x hxP).trans hCSK, fun y hy hxy => ?_⟩
      have hyP : y ∈ U ∩ Metric.ball x₀ (η' / 4) := by
        refine ⟨hGU hy, ?_⟩
        rw [Metric.mem_ball]
        have := dist_triangle y x x₀
        rw [dist_comm y x] at this
        linarith
      exact (hvh x hxP y hyP).trans
        (mul_le_mul_of_nonneg_right hCSK (Real.rpow_nonneg dist_nonneg _))
    · rw [← hρ₂def] at hxU
      have hxU' : Metric.ball x (2 * (ρ₂ / 2)) ⊆ U := by
        rw [show 2 * (ρ₂ / 2) = ρ₂ by ring]; exact hxU
      have hF := section2_sep_holder_far hsol hΩc hDc β hβ0 hβ1 (ρ₂ / 2) CV (by linarith) hCV hV
        hfin w hwC hwae x hxU'
      rw [hΦdef] at hF
      obtain ⟨hws, hwh⟩ := hF
      have hxx : x ∈ Metric.ball x (ρ₂ / 2) := Metric.mem_ball_self (by linarith)
      have hCVK : CV * Φ ≤ K * Φ := by
        exact mul_le_mul_of_nonneg_right
          (le_trans (le_mul_of_one_le_right hCV.le (by linarith)) hK2) hΦ
      have hCVK' : CV * Φ * (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ)) ≤ K * Φ := by
        have h1 : CV * Φ * (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ)) =
            CV * (2 * (ρ₂ / 2)) ^ (1 - (β : ℝ)) * Φ := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (le_trans (mul_le_mul_of_nonneg_left (by linarith) hCV.le) hK2) hΦ
      refine ⟨(hws x hxx).trans hCVK, fun y _ hxy => ?_⟩
      have hyy : y ∈ Metric.ball x (ρ₂ / 2) := by
        rw [Metric.mem_ball, dist_comm]; linarith
      exact (hwh x hxx y hyy).trans
        (mul_le_mul_of_nonneg_right hCVK' (Real.rpow_nonneg dist_nonneg _))
  have hglue := section2_sep_holder_value_gluing β hβ0
    (Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) w (K * Φ) (K * Φ) s (mul_nonneg hK0 hΦ)
    (mul_nonneg hK0 hΦ) hs (fun x hx => (hpt x hx).1) (fun x hx y hy hxy => (hpt x hx).2 y hy hxy)
  refine hglue.trans ?_
  rw [hΦe, ← ENNReal.ofReal_mul hCpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K * Φ + (K * Φ + 2 * (K * Φ) / s ^ (β : ℝ)) =
      (K + (K + 2 * K / s ^ (β : ℝ))) * Φ := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith) hΦ

end PaperFormalization.Internal

end
