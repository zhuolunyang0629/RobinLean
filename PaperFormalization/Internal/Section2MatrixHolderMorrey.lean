module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
import PaperFormalization.Internal.Section2InclusionExponent

/-! # Matrix Hölder estimate (GT 8.36 route): the Morrey step on the collar

If the localised function `v ∈ H¹(K)` is bounded by `Ku` and `∇v ∈ L^p(K)`, `p = n/(1-β)`, the Morrey
bound of `K` gives a continuous representative on `closure K`; on any `S ⊆ K` where `v = u` it is a
`C^β` representative of `u` with sup norm plus Hölder seminorm bounded by `C(|K|^{1/p} Ku + ‖∇v‖_p)`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The final Morrey step on the collar shape `K`, restricted to `S ⊆ K`. -/
theorem section2_matrix_holder_morrey_step {n : ℕ} {β : ℝ≥0} {K : 𝒪 n} {CM : ℝ}
    (hM : section2_matrix_morrey_bound n β K CM) (hKfin : volume (K : Set (𝔼 n)) < ⊤)
    (v : ↥(Sobolev.h1_subspace K)) {Ku : ℝ}
    (hvb : ∀ᵐ x ∂volume.restrict (K : Set (𝔼 n)), ‖(v.val.fst : 𝔼 n → ℝ) x‖ ≤ Ku)
    (hvg : MemLp (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
      (volume.restrict (K : Set (𝔼 n))))
    {S : Set (𝔼 n)} (hSK : S ⊆ (K : Set (𝔼 n))) (u : 𝔼 n → ℝ)
    (hu : (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict S] u) :
    ∃ w : 𝔼 n → ℝ,
      w =ᵐ[volume.restrict S] u ∧ ContinuousOn w (closure S) ∧
      Section3.section3SupNorm S w + Section3.section3HolderSeminorm β S w ≤
        ENNReal.ofReal CM *
          (volume (K : Set (𝔼 n)) ^ (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ *
              ENNReal.ofReal Ku +
            eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
              (volume.restrict (K : Set (𝔼 n)))) := by
  have hfb := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
    (Lp.aestronglyMeasurable v.val.fst) hvb
  rw [Measure.restrict_apply_univ] at hfb
  have hfm : MemLp (v.val.fst : 𝔼 n → ℝ) (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
      (volume.restrict (K : Set (𝔼 n))) :=
    hfb.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hKfin.ne)
      ENNReal.ofReal_lt_top)
  obtain ⟨w, hwc, hwae, hwb⟩ := hM (v.val.fst : 𝔼 n → ℝ) (v.val.snd : 𝔼 n → 𝔼 n) v.property hfm hvg
  have hSc : S ⊆ closure (K : Set (𝔼 n)) := hSK.trans subset_closure
  have hwS : w =ᵐ[volume.restrict S] (v.val.fst : 𝔼 n → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hSK hwae
  refine ⟨w, hwS.trans hu,
    hwc.mono (closure_minimal hSc isClosed_closure), ?_⟩
  calc Section3.section3SupNorm S w + Section3.section3HolderSeminorm β S w
      ≤ Section3.section3SupNorm (closure (K : Set (𝔼 n))) w +
          Section3.section3HolderSeminorm β (closure (K : Set (𝔼 n))) w :=
        add_le_add (section2_sup_norm_mono_set hSc w) (section2_holder_seminorm_mono_set β hSc w)
    _ ≤ _ := hwb
    _ ≤ _ := by gcongr

end PaperFormalization.Internal

end
