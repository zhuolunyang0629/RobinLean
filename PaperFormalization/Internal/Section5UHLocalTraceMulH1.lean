module

public import PaperFormalization.Internal.H1Cutoff
public import PaperFormalization.Internal.H1Representative
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section5UHLocalTraceMulLp

/-! # Multiplication by a smooth compactly supported cutoff as a continuous map on `H¹`

The map `u ↦ χ u` is defined through the weak-gradient product rule and made continuous by the
closed graph theorem. -/

set_option autoImplicit false

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff

public section

namespace PaperFormalization.Internal

theorem section5UH_h1_ext_of_fst_ae {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (w w' : ↥(h1_subspace Ω))
    (h : (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (w'.val.fst : EuclideanSpace ℝ (Fin d) → ℝ)) : w = w' := by
  have hs : w.val.fst = w'.val.fst := Lp.ext h
  have hg : w.val.snd = w'.val.snd :=
    lp_eq_of_has_weak_gradient_on w.val.fst w.property (hs ▸ w'.property)
  exact Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext hs hg))

theorem section5UH_exists_h1_mul_ae {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (u : ↥(h1_subspace W)) : ∃ w : ↥(h1_subspace W),
      ((w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  have hf : mem_h1_on W (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ⟨Lp.memLp _, u.val.snd, Lp.memLp _, u.property⟩
  obtain ⟨U, G, hUf, hG⟩ := mem_h1_on_iff_exists_lp_pair.mp
    (mem_h1_on_mul_contDiff_of_hasCompactSupport hf hχ hc)
  exact ⟨⟨WithLp.toLp 2 (U, G), hG⟩, hUf⟩

theorem section5UH_h1_mul_add {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (M : ↥(h1_subspace W) → ↥(h1_subspace W))
    (hM : ∀ u, ((M u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) (u v : ↥(h1_subspace W)) :
    M (u + v) = M u + M v := by
  apply section5UH_h1_ext_of_fst_ae
  filter_upwards [hM (u + v), hM u, hM v, Lp.coeFn_add u.val.fst v.val.fst,
    Lp.coeFn_add (M u).val.fst (M v).val.fst] with x h1 h2 h3 h4 h5
  have e1 : (M (u + v)).val.fst x = χ x * (u.val.fst x + v.val.fst x) := by
    rw [h1]; exact congrArg (fun t => χ x * t) h4
  have e2 : (M u + M v).val.fst x = (M u).val.fst x + (M v).val.fst x := h5
  rw [e1, e2, h2, h3]; ring

theorem section5UH_h1_mul_smul {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (M : ↥(h1_subspace W) → ↥(h1_subspace W))
    (hM : ∀ u, ((M u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) (c : ℝ) (u : ↥(h1_subspace W)) :
    M (c • u) = c • M u := by
  apply section5UH_h1_ext_of_fst_ae
  filter_upwards [hM (c • u), hM u, Lp.coeFn_smul c u.val.fst,
    Lp.coeFn_smul c (M u).val.fst] with x h1 h2 h3 h4
  have e1 : (M (c • u)).val.fst x = χ x * (c * u.val.fst x) := by
    rw [h1]; exact congrArg (fun t => χ x * t) h3
  have e2 : (c • M u).val.fst x = c * (M u).val.fst x := h4
  rw [e1, e2, h2]; ring


theorem section5UH_h1_fst_continuous {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} :
    Continuous fun z : ↥(h1_subspace W) => z.val.fst :=
  (WithLp.fstL 2 ℝ _ _).continuous.comp continuous_subtype_val

theorem section5UH_h1_linear_continuous_of_fst {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (L : ↥(h1_subspace W) →ₗ[ℝ] ↥(h1_subspace W))
    (A : Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hLA : ∀ u, (L u).val.fst = A u.val.fst) : Continuous L := by
  refine LinearMap.continuous_of_seq_closed_graph L ?_
  intro u x y hu hLu
  have h1 := ((A.continuous.comp section5UH_h1_fst_continuous).tendsto x).comp hu
  have h2 := (section5UH_h1_fst_continuous.tendsto y).comp hLu
  have h3 : Filter.Tendsto (fun k => (L (u k)).val.fst) Filter.atTop (nhds (A x.val.fst)) := by
    simp only [hLA]
    exact h1
  have h4 : y.val.fst = A x.val.fst := tendsto_nhds_unique h2 h3
  exact section5UH_h1_ext_of_fst_ae y (L x) (Lp.ext_iff.mp (h4.trans (hLA x).symm))

theorem section5UH_exists_h1_mul_clm_of {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hAex : ∃ A : Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))),
      ∀ f : Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))),
      (A f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * f x) :
    ∃ M' : ↥(h1_subspace W) →L[ℝ] ↥(h1_subspace W), ∀ u,
      ((M' u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  choose A hA using hAex
  choose M hM using section5UH_exists_h1_mul_ae (W := W) hχ hc
  let L : ↥(h1_subspace W) →ₗ[ℝ] ↥(h1_subspace W) :=
    { toFun := M, map_add' := section5UH_h1_mul_add M hM, map_smul' := section5UH_h1_mul_smul M hM }
  have hLA : ∀ u, (L u).val.fst = A u.val.fst := fun u =>
    Lp.ext ((hM u).trans (hA u.val.fst).symm)
  exact ⟨⟨L, section5UH_h1_linear_continuous_of_fst L A hLA⟩, hM⟩

theorem section5UH_exists_bound_of_contDiff_hasCompactSupport {n : ℕ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) : ∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C :=
  hc.exists_bound_of_continuous hχ.continuous

theorem section5UH_exists_lp_mul_clm_euclid {n : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))),
      ∀ f : Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))),
      (A f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * f x := by
  obtain ⟨C, hC⟩ := section5UH_exists_bound_of_contDiff_hasCompactSupport hχ hc
  exact section5UH_exists_lp_mul_clm _ hχ.continuous.aestronglyMeasurable hC

theorem section5UH_exists_h1_mul_clm {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M : ↥(h1_subspace W) →L[ℝ] ↥(h1_subspace W), ∀ u,
      ((M u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  exact section5UH_exists_h1_mul_clm_of hχ hc (section5UH_exists_lp_mul_clm_euclid W hχ hc)

end PaperFormalization.Internal
