module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Sets.Opens
import PaperFormalization.Internal.H1Cutoff
import PaperFormalization.Internal.H1Translation
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientSupportTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform neighborhood for translated localized H¹ pairs

The neighborhood is built from the translated domain and the translated
cutoff support, before an H¹ element is introduced.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- A local inward translation supplies one shared open neighborhood on which
every H¹ element has its translated localized weak-gradient pair. -/
theorem exists_open_h1_pair_of_local_inward_shift_uniform
    {d : ℕ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (a : EuclideanSpace ℝ (Fin d))
    (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ Metric.ball x (r / 2))
    (ha : ‖a‖ < r / 2)
    (hshift : ∀ z ∈ closure (W : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.ball x r, z + a ∈ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)),
      closure (W : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ u : h1_subspace W,
        let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
          (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ χ y * u.val.fst y) (z + a)
        let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
          (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ χ y • u.val.snd y + u.val.fst y • gradient χ y) (z + a)
        MemLp F 2 volume ∧ MemLp G 2 volume ∧ Sobolev.has_weak_gradient_on V F G := by
  classical
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hsχ.trans Metric.ball_subset_closedBall)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hgrad_support : tsupport (gradient χ) ⊆ tsupport χ := by
    change tsupport
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ χ) ⊆
        tsupport χ
    exact (tsupport_comp_subset
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
      (fderiv ℝ χ)).trans (tsupport_fderiv_subset ℝ)
  have hχtop : MemLp χ ⊤ μ := hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgradtop : MemLp (gradient χ) ⊤ μ :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact μ
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{z | z + a ∈ W}, W.isOpen.preimage (continuous_id.add_const a)⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := {z | z + a ∈ tsupport χ}
  have hK : IsClosed K := (isClosed_tsupport χ).preimage (continuous_id.add_const a)
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(U : Set (EuclideanSpace ℝ (Fin d))) ∪ Kᶜ, U.isOpen.union hK.isOpen_compl⟩
  have hclosure : closure (W : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    change z ∈ (U : Set (EuclideanSpace ℝ (Fin d))) ∨ z ∉ K
    by_cases hzK : z ∈ K
    · left
      apply hshift z ⟨hz, ?_⟩
      have hza : dist (z + a) x < r / 2 := hsχ hzK
      change dist z x < r
      calc
        dist z x ≤ dist z (z + a) + dist (z + a) x := dist_triangle _ _ _
        _ = ‖a‖ + dist (z + a) x := by rw [dist_self_add_right]
        _ < r / 2 + r / 2 := add_lt_add ha hza
        _ = r := add_halves r
    · exact Or.inr hzK
  have hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ∩ K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro z ⟨hzV, hzK⟩
    change z ∈ (U : Set (EuclideanSpace ℝ (Fin d))) ∨ z ∉ K at hzV
    exact hzV.elim id (fun hznot ↦ False.elim (hznot hzK))
  refine ⟨V, hclosure, ?_⟩
  intro u
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * u.val.fst y
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ χ y • u.val.snd y + u.val.fst y • gradient χ y
  let p0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    (W : Set (EuclideanSpace ℝ (Fin d))).indicator p
  let q0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (W : Set (EuclideanSpace ℝ (Fin d))).indicator q
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ p0 (z + a)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ q0 (z + a)
  change MemLp F 2 volume ∧ MemLp G 2 volume ∧ has_weak_gradient_on V F G
  have hp : MemLp p 2 μ := hχtop.mul (Lp.memLp u.val.fst)
  have hq : MemLp q 2 μ := (hχtop.smul (Lp.memLp u.val.snd)).add
    ((Lp.memLp u.val.fst).smul hgradtop)
  have hp0 : MemLp p0 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hq0 : MemLp q0 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hq
  have hp0ae : p0 =ᵐ[μ] p :=
    indicator_ae_eq_restrict W.isOpen.measurableSet.nullMeasurableSet
  have hq0ae : q0 =ᵐ[μ] q :=
    indicator_ae_eq_restrict W.isOpen.measurableSet.nullMeasurableSet
  have hp0q0 : has_weak_gradient_on W p0 q0 :=
    (has_weak_gradient_on_congr_ae hp0ae hq0ae).mpr
      (has_weak_gradient_on_mul_contDiff u.property hχ)
  have hT : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + a)
      volume volume := measurePreserving_add_right volume a
  have hF : MemLp F 2 volume := hp0.comp_measurePreserving hT
  have hG : MemLp G 2 volume := hq0.comp_measurePreserving hT
  have hFGU : has_weak_gradient_on U F G := has_weak_gradient_on_comp_add_right hp0q0 a
  have hFsupport : Function.support F ⊆ K := by
    intro z hz
    by_contra hzK
    have hχz : χ (z + a) = 0 := image_eq_zero_of_notMem_tsupport hzK
    apply hz
    change (W : Set (EuclideanSpace ℝ (Fin d))).indicator p (z + a) = 0
    by_cases hzW : z + a ∈ W
    · rw [Set.indicator_of_mem hzW]
      change χ (z + a) * u.val.fst (z + a) = 0
      rw [hχz, zero_mul]
    · exact Set.indicator_of_notMem hzW p
  have hGsupport : Function.support G ⊆ K := by
    intro z hz
    by_contra hzK
    have hχz : χ (z + a) = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hgradz : gradient χ (z + a) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hzgrad ↦ hzK (hgrad_support hzgrad))
    apply hz
    change (W : Set (EuclideanSpace ℝ (Fin d))).indicator q (z + a) = 0
    by_cases hzW : z + a ∈ W
    · rw [Set.indicator_of_mem hzW]
      change χ (z + a) • u.val.snd (z + a) +
        u.val.fst (z + a) • gradient χ (z + a) = 0
      rw [hχz, hgradz, zero_smul, smul_zero, add_zero]
    · exact Set.indicator_of_notMem hzW q
  exact ⟨hF, hG,
    has_weak_gradient_on_of_inter_support_subset hFGU
      (hF.locallyIntegrable one_le_two) (hG.locallyIntegrable one_le_two)
      hK hFsupport hGsupport hVU⟩

end PaperFormalization.Internal

end
