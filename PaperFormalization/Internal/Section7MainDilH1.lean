module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section5ReducedDilationLp
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.WeakGradientBasic

/-! # The `H¹`/trace dilation statement, H¹ part: transport of `H¹` pairs under the dilation `x ↦ s • x`

For `s > 0` and open sets with `W' = s • W`, an `H¹(W)` pair `(w, ∇w)` gives the `H¹(W')` pair
`(w(s⁻¹ ·), s⁻¹ (∇w)(s⁻¹ ·))` (the C¹-diffeomorphism theorem `has_weak_gradient_on_comp_diffeo`
with `X = s⁻¹ •`, whose adjoint derivative is multiplication by `s⁻¹`). Almost-everywhere identities on
`W'` pull back along `x ↦ s • x` to almost-everywhere identities on `W` (`section5_dilation_ae_eq`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

/-- If `W' = s • W` with `s > 0`, the dilation by `s` pulls `W'` back to `W`. -/
theorem section7_dil_preimage {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => s • x) '' W) :
    (fun x : EuclideanSpace ℝ (Fin d) => s • x) ⁻¹' W' = W := by
  subst hW'
  exact Set.preimage_image_eq W (smul_right_injective _ hs.ne')

/-- Almost-everywhere identities on `W' = s • W` pull back along `x ↦ s • x` to `W`. -/
theorem section7_dil_ae_pullback {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => s • x) '' W)
    {V : Type*} {f g : EuclideanSpace ℝ (Fin d) → V} (hfg : f =ᵐ[volume.restrict W'] g) :
    ∀ᵐ x ∂volume.restrict W, f (s • x) = g (s • x) := by
  have h := section5_dilation_ae_eq d s hs W' hfg
  rw [section7_dil_preimage s hs W W' hW'] at h
  exact h

/-- Weak gradients on `W` push forward to weak gradients on `W' = s • W`:
`∇(f(s⁻¹ ·)) = s⁻¹ (∇f)(s⁻¹ ·)`, with the `L²` memberships. -/
theorem section7_dil_has_weak_gradient {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hW' : (W' : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x => s • x) '' (W : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hfg : Sobolev.has_weak_gradient_on W f g) :
    MemLp (fun y => f (s⁻¹ • y)) 2 (volume.restrict (W' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MemLp (fun y => s⁻¹ • g (s⁻¹ • y)) 2
      (volume.restrict (W' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Sobolev.has_weak_gradient_on W' (fun y => f (s⁻¹ • y)) (fun y => s⁻¹ • g (s⁻¹ • y)) := by
  have h := has_weak_gradient_on_comp_diffeo (d := d) W W'
    (fun y => s⁻¹ • y) (fun x => s • x)
    (fun y hy => by
      have hy' : y ∈ (W' : Set (EuclideanSpace ℝ (Fin d))) := hy
      rw [hW'] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      change s⁻¹ • s • x ∈ (W : Set (EuclideanSpace ℝ (Fin d)))
      rwa [inv_smul_smul₀ hs.ne'])
    (fun x hx => by
      change s • x ∈ (W' : Set (EuclideanSpace ℝ (Fin d)))
      rw [hW']
      exact ⟨x, hx, rfl⟩)
    (fun y _ => smul_inv_smul₀ hs.ne' y) (fun x _ => inv_smul_smul₀ hs.ne' x)
    (contDiff_id.const_smul s⁻¹).contDiffOn (contDiff_id.const_smul s).contDiffOn
    (s + s⁻¹)
    (fun y _ => by
      have h := section5_dilation_norm_fderiv_le d s⁻¹ (inv_pos.mpr hs) y
      rwa [inv_inv, add_comm] at h)
    (fun x _ => section5_dilation_norm_fderiv_le d s hs x)
    f g hf hg hfg
  simp only [section5_dilation_adjoint_fderiv] at h
  exact h

/-- The transported `H¹(W')` pair of an `H¹(W)` pair, with its representatives on `W'`. -/
theorem section7_dil_h1_exists {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hW' : (W' : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x => s • x) '' (W : Set (EuclideanSpace ℝ (Fin d))))
    (w : ↥(Sobolev.h1_subspace W)) :
    ∃ w' : ↥(Sobolev.h1_subspace W'),
      (w'.val.fst : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (W' : Set (EuclideanSpace ℝ (Fin d)))]
          (fun y => w.val.fst (s⁻¹ • y)) ∧
      (w'.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (W' : Set (EuclideanSpace ℝ (Fin d)))]
          (fun y => s⁻¹ • w.val.snd (s⁻¹ • y)) := by
  have hw : Sobolev.has_weak_gradient_on W (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ)
      (w.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := w.property
  obtain ⟨hF, hG, hFG⟩ := section7_dil_has_weak_gradient s hs W W' hW' _ _
    (Lp.memLp w.val.fst) (Lp.memLp w.val.snd) hw
  refine ⟨⟨WithLp.toLp 2 (hF.toLp _, hG.toLp _), ?_⟩, hF.coeFn_toLp, hG.coeFn_toLp⟩
  change Sobolev.has_weak_gradient_on W' (⇑(hF.toLp _)) (⇑(hG.toLp _))
  exact (has_weak_gradient_on_congr_ae hF.coeFn_toLp hG.coeFn_toLp).mpr hFG

end PaperFormalization.Internal

end
