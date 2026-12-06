module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperFormalization.Internal.Section2MatrixCaccioppoliCutoff
import PaperFormalization.Internal.Section2AdequacyHelpers
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientSupportTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-! GT 8.36 route, matrix Hölder estimate: the zero extension of `ηu` from `W` is an `H¹(K)` function. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The zero extension of `η u` from `W` is an `H¹(K)` function. -/
theorem section2_matrix_localization_extend {n : ℕ} {W K : 𝒪 n} (u : ↥(Sobolev.h1_subspace W))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hKS : (K : Set (𝔼 n)) ∩ tsupport η ⊆ W) :
    ∃ v : ↥(Sobolev.h1_subspace K),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (K : Set (𝔼 n))]
        (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) ∧
      (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (K : Set (𝔼 n))]
        (fun x => η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x) := by
  obtain ⟨hf2, hg2, hfg⟩ := section2_matrix_caccioppoli_cutoff u hη hηc
  have hWm : MeasurableSet (W : Set (𝔼 n)) := W.isOpen.measurableSet
  let f : 𝔼 n → ℝ := (W : Set (𝔼 n)).indicator (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x)
  let g : 𝔼 n → 𝔼 n := (W : Set (𝔼 n)).indicator
    (fun x => η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x)
  have hfW : f =ᵐ[volume.restrict (W : Set (𝔼 n))] _ := indicator_ae_eq_restrict hWm.nullMeasurableSet
  have hgW : g =ᵐ[volume.restrict (W : Set (𝔼 n))] _ := indicator_ae_eq_restrict hWm.nullMeasurableSet
  have hfg' : has_weak_gradient_on W f g := (has_weak_gradient_on_congr_ae hfW.symm hgW.symm).mp hfg
  have hf2' : MemLp f 2 volume := (memLp_indicator_iff_restrict hWm.nullMeasurableSet).mpr hf2
  have hg2' : MemLp g 2 volume := (memLp_indicator_iff_restrict hWm.nullMeasurableSet).mpr hg2
  have hzero : ∀ x, x ∉ tsupport η → η x = 0 ∧ gradient η x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, Section2Adequacy.gradient_zero_of_not_mem_tsupport hx⟩
  have hfs : Function.support f ⊆ tsupport η := fun x hx => by
    by_contra hxs
    apply hx
    exact Set.indicator_apply_eq_zero.mpr fun _ => by simp only [(hzero x hxs).1, zero_mul]
  have hgs : Function.support g ⊆ tsupport η := fun x hx => by
    by_contra hxs
    apply hx
    exact Set.indicator_apply_eq_zero.mpr fun _ => by
      simp only [(hzero x hxs).1, (hzero x hxs).2, zero_smul, smul_zero, add_zero]
  have hK := has_weak_gradient_on_of_inter_support_subset hfg'
    (hf2'.locallyIntegrable one_le_two) (hg2'.locallyIntegrable one_le_two)
    (isClosed_tsupport η) hfs hgs hKS
  have hfK : f =ᵐ[volume.restrict (K : Set (𝔼 n))] (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) := by
    refine (ae_restrict_iff' K.isOpen.measurableSet).mpr (ae_of_all _ fun x hxK => ?_)
    by_cases hxW : x ∈ (W : Set (𝔼 n))
    · exact Set.indicator_of_mem hxW _
    · have hxs : x ∉ tsupport η := fun hxs => hxW (hKS ⟨hxK, hxs⟩)
      simp only [f, Set.indicator_of_notMem hxW, (hzero x hxs).1, zero_mul]
  have hgK : g =ᵐ[volume.restrict (K : Set (𝔼 n))]
      (fun x => η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x) := by
    refine (ae_restrict_iff' K.isOpen.measurableSet).mpr (ae_of_all _ fun x hxK => ?_)
    by_cases hxW : x ∈ (W : Set (𝔼 n))
    · exact Set.indicator_of_mem hxW _
    · have hxs : x ∉ tsupport η := fun hxs => hxW (hKS ⟨hxK, hxs⟩)
      simp only [g, Set.indicator_of_notMem hxW, (hzero x hxs).1, (hzero x hxs).2, zero_smul,
        smul_zero, add_zero]
  have hf2K : MemLp f 2 (volume.restrict (K : Set (𝔼 n))) := hf2'.restrict _
  have hg2K : MemLp g 2 (volume.restrict (K : Set (𝔼 n))) := hg2'.restrict _
  exact ⟨⟨WithLp.toLp 2 (hf2K.toLp f, hg2K.toLp g),
    (has_weak_gradient_on_congr_ae hf2K.coeFn_toLp hg2K.coeFn_toLp).mpr hK⟩,
    hf2K.coeFn_toLp.trans hfK, hg2K.coeFn_toLp.trans hgK⟩

end PaperFormalization.Internal

end
