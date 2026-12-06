module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Sets.Opens
import PaperFormalization.Internal.LocalizationUniform
import PaperFormalization.Internal.LocalizationUniformPair
import PaperFormalization.Internal.CompactSmoothCutoff
import PaperFormalization.Internal.H1InteriorCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Globalization of a fixed inward-shifted localization

A compact cutoff equal to one near the bounded domain globalizes the shared
neighborhood pair, with an H¹ bound uniform in the input.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

private theorem localization_uniform_scalar_mul_lpNorm_bound
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {χ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : MemLp χ ⊤ μ) (hf : MemLp f 2 μ) :
    lpNorm (fun x ↦ χ x * f x) 2 μ ≤ lpNorm χ ⊤ μ * lpNorm f 2 μ := by
  have h : eLpNorm (fun x ↦ χ x * f x) 2 μ ≤
      eLpNorm χ ⊤ μ * eLpNorm f 2 μ := by
    simpa using eLpNorm_le_eLpNorm_top_mul_eLpNorm
      (p := 2) (b := (· * ·)) (c := 1) (f := χ) (g := f)
      (by fun_prop) hχ.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp)
  have h' := ENNReal.toReal_mono (by finiteness) h
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul] using h'

private theorem localization_uniform_smul_lpNorm_bound
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : MemLp χ ⊤ μ) (hf : MemLp f 2 μ) :
    lpNorm (fun x ↦ χ x • f x) 2 μ ≤ lpNorm χ ⊤ μ * lpNorm f 2 μ := by
  have h : eLpNorm (fun x ↦ χ x • f x) 2 μ ≤
      eLpNorm χ ⊤ μ * eLpNorm f 2 μ :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hχ.aestronglyMeasurable
  have h' := ENNReal.toReal_mono (by finiteness) h
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul] using h'

private theorem localization_uniform_smul_lpNorm_bound_right
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 μ) (hχ : MemLp χ ⊤ μ) :
    lpNorm (fun x ↦ f x • χ x) 2 μ ≤ lpNorm f 2 μ * lpNorm χ ⊤ μ := by
  have h : eLpNorm (fun x ↦ f x • χ x) 2 μ ≤
      eLpNorm f 2 μ * eLpNorm χ ⊤ μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_top
      2 (fun s : ℝ => fun v : EuclideanSpace ℝ (Fin d) => s • v) 1
      continuous_smul hχ.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using! nnnorm_smul_le (f x) (χ x))
  have h' := ENNReal.toReal_mono (by finiteness) h
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul] using h'

/-- A fixed inward shift of a compactly localized H¹ element extends to all
of the ambient space, with one norm constant for the entire H¹ space. -/
theorem exists_global_h1_pair_of_local_inward_shift_uniform
    {d : ℕ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hbounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin d))))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d))
    (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ Metric.ball x (r / 2))
    (ha : ‖a‖ < r / 2)
    (hshift : ∀ z ∈ closure (W : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.ball x r, z + a ∈ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : h1_subspace W,
      ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
        ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          MemLp F 2 volume ∧ MemLp G 2 volume ∧
          Sobolev.has_weak_gradient_on
            (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G ∧
          (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖ ∧
          F =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))]
            (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
              (fun y ↦ χ y * u.val.fst y) (z + a)) := by
  classical
  let hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hsχ.trans Metric.ball_subset_closedBall)
  obtain ⟨Cχ, hCχ, hmul⟩ := localization_uniform_cutoff_multiplier_bound W χ hχ hcχ
  obtain ⟨V, hclosure, hpair⟩ :=
    exists_open_h1_pair_of_local_inward_shift_uniform χ x r a hχ hsχ ha hshift
  obtain ⟨ζ, hζ, hζcompact, hζsupport, hζone, -, -⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact hbounded.isCompact_closure hclosure
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hgradζ_cont : Continuous (gradient ζ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hζ1.continuous_fderiv one_ne_zero)
  have hgradζcompact : HasCompactSupport (gradient ζ) :=
    (hζcompact.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hζtop : MemLp ζ ⊤ volume :=
    hζ.continuous.memLp_top_of_hasCompactSupport hζcompact volume
  have hgradζtop : MemLp (gradient ζ) ⊤ volume :=
    hgradζ_cont.memLp_top_of_hasCompactSupport hgradζcompact volume
  let M : ℝ := lpNorm ζ ⊤ volume
  let N : ℝ := lpNorm (gradient ζ) ⊤ volume
  have hM : 0 ≤ M := by simp [M]
  have hN : 0 ≤ N := by simp [N]
  refine ⟨(2 * M + N + 1) * Cχ, mul_pos (by positivity) hCχ, ?_⟩
  intro u
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * u.val.fst y
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ χ y • u.val.snd y + u.val.fst y • gradient χ y
  let F₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (W : Set (EuclideanSpace ℝ (Fin d))).indicator p (z + a)
  let G₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    (W : Set (EuclideanSpace ℝ (Fin d))).indicator q (z + a)
  have hpairu := hpair u
  change MemLp F₀ 2 volume ∧ MemLp G₀ 2 volume ∧ has_weak_gradient_on V F₀ G₀ at hpairu
  rcases hpairu with ⟨hF₀, hG₀, hF₀G₀⟩
  have hgradχ_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hχ.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgradχcompact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hχtop : MemLp χ ⊤ μ := hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgradχtop : MemLp (gradient χ) ⊤ μ :=
    hgradχ_cont.memLp_top_of_hasCompactSupport hgradχcompact μ
  have hp : MemLp p 2 μ := hχtop.mul (Lp.memLp u.val.fst)
  have hp0 : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator p) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hq : MemLp q 2 μ := (hχtop.smul (Lp.memLp u.val.snd)).add
    ((Lp.memLp u.val.fst).smul hgradχtop)
  have hq0 : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hq
  have hT : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + a)
      volume volume := measurePreserving_add_right volume a
  have hF₀norm : eLpNorm F₀ 2 volume = eLpNorm p 2 μ := by
    calc
      eLpNorm F₀ 2 volume = eLpNorm
          (((W : Set (EuclideanSpace ℝ (Fin d))).indicator p) ∘ fun z ↦ z + a) 2 volume := rfl
      _ = eLpNorm ((W : Set (EuclideanSpace ℝ (Fin d))).indicator p) 2 volume :=
        eLpNorm_comp_measurePreserving hp0.aestronglyMeasurable hT
      _ = eLpNorm p 2 μ :=
        eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
  have hG₀norm : eLpNorm G₀ 2 volume = eLpNorm q 2 μ := by
    calc
      eLpNorm G₀ 2 volume = eLpNorm
          (((W : Set (EuclideanSpace ℝ (Fin d))).indicator q) ∘ fun z ↦ z + a) 2 volume := rfl
      _ = eLpNorm ((W : Set (EuclideanSpace ℝ (Fin d))).indicator q) 2 volume :=
        eLpNorm_comp_measurePreserving hq0.aestronglyMeasurable hT
      _ = eLpNorm q 2 μ :=
        eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
  have horigBound : lpNorm F₀ 2 volume + lpNorm G₀ 2 volume ≤ Cχ * ‖u‖ := by
    have hm := hmul u
    simpa [lpNorm, hF₀norm, hG₀norm, p, q] using hm
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ζ z * F₀ z
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    ζ z • G₀ z + F₀ z • gradient ζ z
  have hF : MemLp F 2 volume := hζtop.mul hF₀
  have hG : MemLp G 2 volume := (hζtop.smul hG₀).add (hF₀.smul hgradζtop)
  have hFG : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G := by
    simpa only [F, G] using
      has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset
        hF₀G₀ hζ hζcompact hζsupport
  have hFbound : lpNorm F 2 volume ≤ M * lpNorm F₀ 2 volume := by
    simpa only [F, M] using localization_uniform_scalar_mul_lpNorm_bound hζtop hF₀
  have hG1bound : lpNorm (fun z ↦ ζ z • G₀ z) 2 volume ≤ M * lpNorm G₀ 2 volume := by
    simpa only [M] using localization_uniform_smul_lpNorm_bound hζtop hG₀
  have hG2bound : lpNorm (fun z ↦ F₀ z • gradient ζ z) 2 volume ≤
      lpNorm F₀ 2 volume * N := by
    simpa only [N] using localization_uniform_smul_lpNorm_bound_right hF₀ hgradζtop
  have hGbound : lpNorm G 2 volume ≤ M * lpNorm G₀ 2 volume +
      N * lpNorm F₀ 2 volume := by
    have hsum : lpNorm
        (fun z ↦ ζ z • G₀ z + F₀ z • gradient ζ z) 2 volume ≤
        lpNorm (fun z ↦ ζ z • G₀ z) 2 volume +
          lpNorm (fun z ↦ F₀ z • gradient ζ z) 2 volume :=
      lpNorm_add_le (f := fun z ↦ ζ z • G₀ z)
        (g := fun z ↦ F₀ z • gradient ζ z) (hζtop.smul hG₀)
        (by norm_num : (1 : ENNReal) ≤ 2)
    simpa only [G] using
      hsum.trans (add_le_add hG1bound (by simpa [mul_comm] using hG2bound))
  have houterBound : lpNorm F 2 volume + lpNorm G 2 volume ≤
      (2 * M + N + 1) * (lpNorm F₀ 2 volume + lpNorm G₀ 2 volume) := by
    have hFnonneg := lpNorm_nonneg (f := F₀) (p := 2) (μ := volume)
    have hGnonneg := lpNorm_nonneg (f := G₀) (p := 2) (μ := volume)
    nlinarith [hFbound, hGbound, hM, hN, hFnonneg, hGnonneg,
      mul_nonneg hM hFnonneg, mul_nonneg hM hGnonneg, mul_nonneg hN hFnonneg]
  have htotal : lpNorm F 2 volume + lpNorm G 2 volume ≤
      ((2 * M + N + 1) * Cχ) * ‖u‖ := by
    calc
      lpNorm F 2 volume + lpNorm G 2 volume ≤
          (2 * M + N + 1) * (lpNorm F₀ 2 volume + lpNorm G₀ 2 volume) := houterBound
      _ ≤ (2 * M + N + 1) * (Cχ * ‖u‖) :=
        mul_le_mul_of_nonneg_left horigBound (by positivity)
      _ = ((2 * M + N + 1) * Cχ) * ‖u‖ := by ring
  have hζeq (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ (W : Set (EuclideanSpace ℝ (Fin d)))) :
      ζ z = 1 := by
    have hnear := hζone.filter_mono (nhds_le_nhdsSet (subset_closure hz))
    exact hnear.self_of_nhds
  have hFae : F =ᵐ[μ] F₀ := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    simp only [F, hζeq z hz, one_mul]
  refine ⟨F, G, hF, hG, hFG, ?_, ?_⟩
  · simpa only [toReal_eLpNorm] using htotal
  · simpa only [F₀, p] using hFae

end PaperFormalization.Internal

end
