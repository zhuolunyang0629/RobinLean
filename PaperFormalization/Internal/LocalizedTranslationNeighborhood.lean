module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperFormalization.Internal.H1Cutoff
import PaperFormalization.Internal.H1Translation
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientSupportTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Localized translated pairs on a neighborhood of the domain closure

A small local inward shift and a smooth cutoff supported in a smaller ball
give literal translated indicator extensions that form a weak-gradient pair
on an open neighborhood of the domain closure. Both components are globally
square integrable. No whole-space weak relation for raw zero extension is
asserted.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- Local inward geometry turns translated indicator extensions of a smooth
localization into an actual weak-gradient pair on a neighborhood of the domain
closure, retaining global square integrability of both literal components. -/
theorem exists_open_h1_pair_of_local_inward_shift
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (a : EuclideanSpace ℝ (Fin d))
    (hfg : has_weak_gradient_on Ω f g)
    (hflp : MemLp f 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hglp : MemLp g 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ Metric.ball x (ρ / 2))
    (ha : ‖a‖ < ρ / 2)
    (hshift : ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.ball x ρ,
      z + a ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
    let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ χ y • g y + f y • gradient χ y
    let F : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator p (z + a)
    let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator q (z + a)
    ∃ V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)),
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      MemLp F 2 volume ∧ MemLp G 2 volume ∧
      has_weak_gradient_on V F G := by
  classical
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ χ y • g y + f y • gradient χ y
  let p0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator p
  let q0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator q
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ p0 (z + a)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ q0 (z + a)
  change ∃ V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)),
    closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin d))) ∧
    MemLp F 2 volume ∧ MemLp G 2 volume ∧ has_weak_gradient_on V F G
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (ρ / 2)).of_isClosed_subset (isClosed_tsupport χ)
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
  have hχtop : MemLp χ ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ _
  have hgradtop : MemLp (gradient χ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact _
  have hp : MemLp p 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hχtop.mul hflp
  have hq : MemLp q 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hχtop.smul hglp).add (hflp.smul hgradtop)
  have hpq : has_weak_gradient_on Ω p q := has_weak_gradient_on_mul_contDiff hfg hχ
  have hp0 : MemLp p0 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hq0 : MemLp q0 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hq
  have hp0ae : p0 =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] p :=
    indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  have hq0ae : q0 =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] q :=
    indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  have hp0q0 : has_weak_gradient_on Ω p0 q0 :=
    (has_weak_gradient_on_congr_ae hp0ae hq0ae).mpr hpq
  have hT : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + a)
      volume volume := measurePreserving_add_right volume a
  have hF : MemLp F 2 volume := hp0.comp_measurePreserving hT
  have hG : MemLp G 2 volume := hq0.comp_measurePreserving hT
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{z | z + a ∈ Ω}, Ω.isOpen.preimage (continuous_id.add_const a)⟩
  have hFGU : has_weak_gradient_on U F G :=
    has_weak_gradient_on_comp_add_right hp0q0 a
  let K : Set (EuclideanSpace ℝ (Fin d)) := {z | z + a ∈ tsupport χ}
  have hK : IsClosed K := (isClosed_tsupport χ).preimage (continuous_id.add_const a)
  have hFsupport : Function.support F ⊆ K := by
    intro z hz
    by_contra hzK
    have hχz : χ (z + a) = 0 := image_eq_zero_of_notMem_tsupport hzK
    apply hz
    change (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator p (z + a) = 0
    by_cases hzΩ : z + a ∈ Ω
    · rw [Set.indicator_of_mem hzΩ]
      change χ (z + a) * f (z + a) = 0
      rw [hχz, zero_mul]
    · exact Set.indicator_of_notMem hzΩ p
  have hGsupport : Function.support G ⊆ K := by
    intro z hz
    by_contra hzK
    have hχz : χ (z + a) = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hgradz : gradient χ (z + a) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hzgrad ↦ hzK (hgrad_support hzgrad))
    apply hz
    change (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator q (z + a) = 0
    by_cases hzΩ : z + a ∈ Ω
    · rw [Set.indicator_of_mem hzΩ]
      change χ (z + a) • g (z + a) + f (z + a) • gradient χ (z + a) = 0
      rw [hχz, hgradz, zero_smul, smul_zero, add_zero]
    · exact Set.indicator_of_notMem hzΩ q
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(U : Set (EuclideanSpace ℝ (Fin d))) ∪ Kᶜ, U.isOpen.union hK.isOpen_compl⟩
  have hclosure : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    change z ∈ (U : Set (EuclideanSpace ℝ (Fin d))) ∨ z ∉ K
    by_cases hzK : z ∈ K
    · left
      apply hshift z ⟨hz, ?_⟩
      have hza : dist (z + a) x < ρ / 2 := hsχ hzK
      change dist z x < ρ
      calc
        dist z x ≤ dist z (z + a) + dist (z + a) x := dist_triangle _ _ _
        _ = ‖a‖ + dist (z + a) x := by rw [dist_self_add_right]
        _ < ρ / 2 + ρ / 2 := add_lt_add ha hza
        _ = ρ := add_halves ρ
    · exact Or.inr hzK
  have hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ∩ K ⊆
      (U : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro z ⟨hzV, hzK⟩
    change z ∈ (U : Set (EuclideanSpace ℝ (Fin d))) ∨ z ∉ K at hzV
    exact hzV.elim id (fun hznot ↦ False.elim (hznot hzK))
  refine ⟨V, hclosure, hF, hG, ?_⟩
  exact has_weak_gradient_on_of_inter_support_subset hFGU
    (hF.locallyIntegrable one_le_two) (hG.locallyIntegrable one_le_two)
    hK hFsupport hGsupport hVU

end PaperFormalization.Internal

end
