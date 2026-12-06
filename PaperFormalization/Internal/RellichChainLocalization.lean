module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Support
import PaperFormalization.Internal.LocalizationPieces
import PaperFormalization.Internal.LocalizationUniform
import PaperFormalization.Internal.LocalizationUniformExtension
import PaperFormalization.Internal.FiniteInwardCover
import PaperFormalization.Internal.FiniteSmoothPartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! # Uniform approximate extensions from the local inward estimate -/

set_option autoImplicit false

public section
open MeasureTheory PaperFormalization Filter
open scoped Topology ContDiff BigOperators NNReal
namespace PaperFormalization.Internal

private theorem rellichChain_sum_budget (m : ℕ) (δ ε R : ℝ)
    (h : ((m : ℝ) + 1) * δ = ε) :
    (∑ _i : Option (Fin m), δ * R) = ε * R := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, h]

private theorem rellichChain_sum_pairs {d : ℕ} {ι : Type} [Fintype ι]
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ι → EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i, MemLp (F i) 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hweak : ∀ i, Sobolev.has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (F i) (G i))
    (hsum : (fun z ↦ ∑ i, p i z) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] q) :
    MemLp (fun z ↦ ∑ i, F i z) 2 volume ∧
    MemLp (fun z ↦ ∑ i, G i z) 2 volume ∧
    Sobolev.has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ ∑ i, F i z) (fun z ↦ ∑ i, G i z) ∧
    (eLpNorm (fun z ↦ ∑ i, F i z) 2 volume).toReal +
      (eLpNorm (fun z ↦ ∑ i, G i z) 2 volume).toReal ≤
      ∑ i, ((eLpNorm (F i) 2 volume).toReal + (eLpNorm (G i) 2 volume).toReal) ∧
    (eLpNorm (fun z ↦ (∑ i, F i z) - q z) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      ∑ i, (eLpNorm (fun z ↦ F i z - p i z) 2
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  have hb := localization_pieces_finite_sum_bounds W ι F G p hF hG hp hweak
  refine ⟨memLp_finsetSum _ (fun i _ ↦ hF i), memLp_finsetSum _ (fun i _ ↦ hG i),
    hb.1, hb.2.1, ?_⟩
  have heq : (fun z ↦ (∑ i, F i z) - q z) =ᵐ[volume.restrict
      (W : Set (EuclideanSpace ℝ (Fin d)))] (fun z ↦ ∑ i, (F i z - p i z)) := by
    filter_upwards [hsum] with z hz
    rw [Finset.sum_sub_distrib, hz]
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae heq)).trans_le hb.2.2

/-- The local inward estimate implies the uniform approximate-extension proposition, keeping all its hypotheses. -/
theorem rellich_r07_of_r03
    (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hR03 :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ (χ : E → ℝ) (x : E) (r : ℝ) (a : E),
      ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball x (r / 2) → ‖a‖ < r / 2 →
      (∀ z ∈ closure (W : Set E) ∩ Metric.ball x r,
        ∀ t ∈ Set.Ioc (0 : ℝ) 1, z + t • a ∈ (W : Set E)) →
      ∀ u : H,
        (eLpNorm (fun z ↦ (W : Set E).indicator
          (fun y ↦ χ y * u.val.fst y) (z + a) - χ z * u.val.fst z) 2 μ).toReal ≤
        ‖a‖ * (eLpNorm (fun z ↦ χ z • u.val.snd z +
          u.val.fst z • gradient χ z) 2 μ).toReal) :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ u : H,
        ∃ F : E → ℝ, ∃ G : E → E,
          MemLp F 2 volume ∧ MemLp G 2 volume ∧
          Sobolev.has_weak_gradient_on (⊤ : TopologicalSpace.Opens E) F G ∧
          (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖ ∧
          (eLpNorm (fun z ↦ F z - u.val.fst z) 2 μ).toReal ≤ ε * ‖u‖ := by
  classical
  intro E μ H hW hLip ε hε
  obtain ⟨m, a, v, ρ, η, hchart, hcover⟩ := exists_finite_inward_boundary_cover hW hLip
  let U : Option (Fin m) → TopologicalSpace.Opens E := fun i ↦
    match i with
    | none => W
    | some j => ⟨Metric.ball (a j) (ρ j / 2), Metric.isOpen_ball⟩
  have hUb : ∀ i, Bornology.IsBounded (U i : Set E) := by
    intro i
    cases i with
    | none => exact hW
    | some j => exact Metric.isBounded_ball
  have hUc : closure (W : Set E) ⊆ ⋃ i, (U i : Set E) := by
    intro x hx
    rcases hcover hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  obtain ⟨χ, hχ, hsum, -⟩ :=
    exists_finite_contDiff_partition_of_isCompact hW.isCompact_closure U hUb hUc
  let δ : ℝ := ε / (m + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : ((m : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  have hpiece : ∀ i : Option (Fin m), ∃ C : ℝ, 0 < C ∧ ∀ u : H,
      ∃ F : E → ℝ, ∃ G : E → E,
        MemLp F 2 volume ∧ MemLp G 2 volume ∧
        Sobolev.has_weak_gradient_on (⊤ : TopologicalSpace.Opens E) F G ∧
        (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖ ∧
        (eLpNorm (fun z ↦ F z - χ i z * u.val.fst z) 2 μ).toReal ≤ δ * ‖u‖ := by
    intro i
    cases i with
    | none =>
      obtain ⟨C, hC, hpair⟩ := localization_pieces_interior_cutoff_pair_bound W
        (χ none) (hχ none).1 (hχ none).2.1 (hχ none).2.2.1
      refine ⟨C, hC, fun u ↦ ?_⟩
      refine ⟨_, _, (hpair u).1, (hpair u).2.1, (hpair u).2.2.1,
        (hpair u).2.2.2, ?_⟩
      simpa only [sub_self, eLpNorm_fun_zero, ENNReal.toReal_zero] using
        mul_nonneg hδ.le (norm_nonneg u)
    | some j =>
      obtain ⟨C, hC, hmul⟩ := localization_uniform_cutoff_multiplier_bound W
        (χ (some j)) (hχ (some j)).1 (hχ (some j)).2.1
      let s : ℝ := min (η j) (min (ρ j / 2) (δ / C)) / 2
      have hs : 0 < s := half_pos (lt_min (hchart j).2.2.2.1
        (lt_min (half_pos (hchart j).2.2.1) (div_pos hδ hC)))
      have hmin : 0 < min (η j) (min (ρ j / 2) (δ / C)) :=
        lt_min (hchart j).2.2.2.1 (lt_min (half_pos (hchart j).2.2.1) (div_pos hδ hC))
      have hsη : s < η j := (half_lt_self hmin).trans_le (min_le_left _ _)
      have hsρ : s < ρ j / 2 := (half_lt_self hmin).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
      have hsδ : s * C ≤ δ := (le_div_iff₀ hC).mp
        (((half_lt_self hmin).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))).le)
      have hnorm : ‖s • v j‖ = s := by rw [norm_smul, (hchart j).2.1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
      have hshift : ∀ z ∈ closure (W : Set E) ∩ Metric.ball (a j) (ρ j),
          ∀ t ∈ Set.Ioc (0 : ℝ) 1, z + t • (s • v j) ∈ (W : Set E) := by
        intro z hz t ht
        rw [smul_smul]
        exact (hchart j).2.2.2.2 z hz (t * s)
          ⟨mul_pos ht.1 hs, (mul_le_of_le_one_left hs.le ht.2).trans_lt hsη⟩
      obtain ⟨D, hD, hpair⟩ := exists_global_h1_pair_of_local_inward_shift_uniform hW
        (χ (some j)) (a j) (ρ j) (s • v j) (hχ (some j)).1
        (hχ (some j)).2.2.1 (by rw [hnorm]; exact hsρ) (fun z hz ↦ by
          simpa only [one_smul] using hshift z hz 1 ⟨zero_lt_one, le_rfl⟩)
      refine ⟨D, hD, fun u ↦ ?_⟩
      exact (hpair u).elim fun F hF ↦ hF.elim fun G hG ↦ by
        refine ⟨F, G, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, ?_⟩
        have heq := eLpNorm_congr_ae (p := 2) (hG.2.2.2.2.sub (Filter.EventuallyEq.rfl
          (f := fun z ↦ χ (some j) z * u.val.fst z)))
        refine (congrArg ENNReal.toReal heq).trans_le ?_
        calc
          _ ≤ ‖s • v j‖ * (eLpNorm (fun z ↦ χ (some j) z • u.val.snd z +
              u.val.fst z • gradient (χ (some j)) z) 2 μ).toReal :=
            hR03 hW hLip _ _ _ _ (hχ (some j)).1 (hχ (some j)).2.2.1
              (by rw [hnorm]; exact hsρ) hshift u
          _ ≤ s * (C * ‖u‖) := by
            rw [hnorm]
            exact mul_le_mul_of_nonneg_left
              ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hmul u)) hs.le
          _ = (s * C) * ‖u‖ := (mul_assoc _ _ _).symm
          _ ≤ δ * ‖u‖ := mul_le_mul_of_nonneg_right hsδ (norm_nonneg u)
  choose C hC hpiece using hpiece
  refine ⟨∑ i, C i, Finset.sum_pos (fun i _ ↦ hC i) Finset.univ_nonempty, fun u ↦ ?_⟩
  choose F G hF hG hweak hbound herr using fun i ↦ hpiece i u
  let p : Option (Fin m) → E → ℝ := fun i z ↦ χ i z * u.val.fst z
  have hp : ∀ i, MemLp (p i) 2 μ := fun i ↦
    ((hχ i).1.continuous.memLp_top_of_hasCompactSupport (hχ i).2.1 μ).mul (Lp.memLp u.val.fst)
  have hpsum : (fun z ↦ ∑ i, p i z) =ᵐ[μ] (fun z ↦ u.val.fst z) := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    simp only [p, ← Finset.sum_mul, hsum z (subset_closure hz), one_mul]
  have hb := rellichChain_sum_pairs W F G p (fun z ↦ u.val.fst z) hF hG hp hweak hpsum
  refine ⟨fun z ↦ ∑ i, F i z, fun z ↦ ∑ i, G i z, hb.1, hb.2.1, hb.2.2.1, ?_, ?_⟩
  · exact hb.2.2.2.1.trans (by simpa only [Finset.sum_mul] using Finset.sum_le_sum (fun i _ ↦ hbound i))
  · exact hb.2.2.2.2.trans ((Finset.sum_le_sum (fun i _ ↦ herr i)).trans_eq
      (rellichChain_sum_budget m δ ε ‖u‖ hδeq))
end PaperFormalization.Internal

end
