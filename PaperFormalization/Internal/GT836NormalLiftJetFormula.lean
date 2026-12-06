module

public import PaperFormalization.Internal.GT836NormalLiftSmoothing
public import PaperFormalization.Internal.GT836NormalLiftBoundary
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.Ring

/-! # Off-plane derivative formula for the variable-scale normal jet -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- Off the interface, the first derivative splits into its tangential
mollification derivative and its normal scale derivative. -/
theorem gt836_normalJet_fderiv_formula
    {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h)
    {t : ℝ} (ht : t ≠ 0) (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    (fderiv ℝ (gt836_normalJet ρ h) (y, t)) z =
      t * (fderiv ℝ (gt836_mollify ρ h |t|) y) z.1 +
        (gt836_mollify ρ h |t| y +
          t * (SignType.sign t : ℝ) *
            deriv (fun s => gt836_mollify ρ h s y) |t|) * z.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := E × ℝ
  let F : P → ℝ := fun q => gt836_mollify ρ h q.2 q.1
  let Q : P → P := fun q => (q.1, |q.2|)
  have hFcont : ContDiffOn ℝ ∞ F {q : P | q.2 ≠ 0} := by
    simpa only [F] using gt836_mollify_contDiff_joint hρ hc hs hh
  have hFa : DifferentiableAt ℝ F (y, |t|) := by
    have hd := hFcont.differentiableOn (by simp)
    exact (hd (y, |t|) (by simp [abs_ne_zero.mpr ht])).differentiableAt
      ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (by simp [abs_ne_zero.mpr ht]))
  let L := fderiv ℝ F (y, |t|)
  let Q' := (ContinuousLinearMap.fst ℝ E ℝ).prod
    ((SignType.sign t : ℝ) • ContinuousLinearMap.snd ℝ E ℝ)
  have hQ : HasFDerivAt Q Q' (y, t) := by
    have hsnd : HasFDerivAt (fun p : P => p.2)
        (ContinuousLinearMap.snd ℝ E ℝ) (y, t) := hasFDerivAt_snd
    have ha := hsnd.abs ht
    have hfst : HasFDerivAt (fun p : P => p.1)
        (ContinuousLinearMap.fst ℝ E ℝ) (y, t) := hasFDerivAt_fst
    have hp := hfst.prodMk ha
    exact hp
  have hFderiv : HasFDerivAt F L (y, |t|) := hFa.hasFDerivAt
  have hM0 := hFderiv.comp (y, t) hQ
  have hM : HasFDerivAt (fun p : P => F (Q p)) (L.comp Q') (y, t) := by
    simpa only [Function.comp_def] using hM0
  have hJet : HasFDerivAt (gt836_normalJet ρ h)
      (t • (L.comp Q') +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F (y, |t|))) (y, t) := by
    have hsnd : HasFDerivAt (fun p : P => p.2)
        (ContinuousLinearMap.snd ℝ E ℝ) (y, t) := hasFDerivAt_snd
    have hj := hsnd.smul hM
    convert hj using 1 <;> ext q <;> simp [gt836_normalJet, F, Q, smul_eq_mul]
  have hsp := HasFDerivAt.comp (x := y) (g := F)
    (f := fun e : E => (e, |t|)) hFderiv (hasFDerivAt_prodMk_left y |t|)
  have hsp' : fderiv ℝ (gt836_mollify ρ h |t|) y = L.comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    simpa only [Function.comp_def, F, L] using hsp.fderiv
  have hsc := HasFDerivAt.comp (x := |t|) (g := F)
    (f := fun s : ℝ => (y, s)) hFderiv (hasFDerivAt_prodMk_right y |t|)
  have hsc' : HasDerivAt (fun s => gt836_mollify ρ h s y) (L (0, 1)) |t| := by
    have hsc2 := hsc.hasDerivAt
    simpa [Function.comp_def, F, L, ContinuousLinearMap.comp_apply] using hsc2
  have hscale : deriv (fun s => gt836_mollify ρ h s y) |t| = L (0, 1) := hsc'.deriv
  have hQapply : Q' z = (z.1, (SignType.sign t : ℝ) * z.2) := by
    simp [Q', smul_eq_mul]
  have hspace (v : E) :
      (fderiv ℝ (gt836_mollify ρ h |t|) y) v = L (v, 0) := by
    rw [hsp']
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hsplit : L (z.1, (SignType.sign t : ℝ) * z.2) =
      L (z.1, 0) + (SignType.sign t : ℝ) * z.2 * L (0, 1) := by
    have hv : (z.1, (SignType.sign t : ℝ) * z.2) = (z.1, 0) + (0, (SignType.sign t : ℝ) * z.2) := by
      ext <;> simp
    have hsecond (c : ℝ) : L (0, c) = c * L (0, 1) := by
      have hp : ((0 : E), c) = c • ((0 : E), (1 : ℝ)) := by
        ext <;> simp
      calc
        L (0, c) = L (c • ((0 : E), (1 : ℝ))) := by rw [← hp]
        _ = c • L (0, 1) := map_smul L c (0, 1)
        _ = c * L (0, 1) := by rw [smul_eq_mul]
    rw [hv, map_add, hsecond]
  rw [hJet.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rw [hQapply, hsplit, ← hspace, hscale]
  simp only [F]
  rw [show (ContinuousLinearMap.snd ℝ E ℝ) z = z.2 from rfl]
  ring

end PaperFormalization.Internal

end
