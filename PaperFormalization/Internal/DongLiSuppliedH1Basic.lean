module

public import PaperFormalization.Frozen.DongLiWeakIdentity
public import PaperFormalization.Frozen.DongLiW1p
public import PaperFormalization.Frozen.DongLiW1pNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.H1Subspace
import PaperFormalization.Internal.DongLiC1BetaLocal
import PaperFormalization.Internal.Section2RegHelpers
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Tactic.NormNum

/-! Almost-everywhere transport and H¹ realization for the Dong–Li identity (`dongli_thm26_identity`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- The frozen C¹,β charts are Lipschitz boundary charts. -/
theorem dongli_supplied_h1_lipschitz {d : ℕ} {β : ℝ≥0} {Ω : dongli_O d}
    (hΩ : Section2.section2_has_c1beta_boundary β Ω) :
    Geometry.has_lipschitz_boundary Ω := by
  intro x hx
  exact (dongli_c1beta_local_chart β Ω hΩ x hx).elim fun r hr =>
    hr.2.elim fun Q hQ => hQ.elim fun ψ hψ => hψ.elim fun L hL =>
      ⟨r, hr.1, Q, ψ, hL.1, L, hL.2.1.lipschitzOnWith, hL.2.2⟩

/-- The Dong–Li weak identity depends only on the gradient a.e. on Ω. -/
theorem dongli_supplied_h1_identity_congr {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    {f : Fin d → dongli_E d → ℝ} {g : dongli_E d → ℝ}
    {ℓ : dongli_boundary_datum d p Ω} {Du Dv : dongli_E d → dongli_E d}
    (h : Du =ᵐ[volume.restrict (Ω : Set (dongli_E d))] Dv) :
    dongli_weak_identity d p Ω f g ℓ Du ↔ dongli_weak_identity d p Ω f g ℓ Dv := by
  unfold dongli_weak_identity
  have heq (ψ : dongli_smooth_tests d) :
      (∫ x in (Ω : Set (dongli_E d)), fderiv ℝ (ψ : dongli_E d → ℝ) x (Du x)) =
        ∫ x in (Ω : Set (dongli_E d)), fderiv ℝ (ψ : dongli_E d → ℝ) x (Dv x) :=
    integral_congr_ae (h.mono fun x hx => congrArg (fderiv ℝ (ψ : dongli_E d → ℝ) x) hx)
  simp only [heq]

/-- Both W¹,p membership and the chosen norm are invariant under a.e. changes. -/
theorem dongli_supplied_h1_w1p_congr {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    {u v : dongli_E d → ℝ} {Du Dv : dongli_E d → dongli_E d}
    (hu : u =ᵐ[volume.restrict (Ω : Set (dongli_E d))] v)
    (hDu : Du =ᵐ[volume.restrict (Ω : Set (dongli_E d))] Dv) :
    (dongli_w1p d p Ω u Du ↔ dongli_w1p d p Ω v Dv) ∧
      dongli_w1p_norm d p Ω u Du = dongli_w1p_norm d p Ω v Dv := by
  constructor
  · exact and_congr (memLp_congr_ae hu)
      (and_congr (memLp_congr_ae hDu) (has_weak_gradient_on_congr_ae hu hDu))
  · exact congrArg₂ (· + ·) (eLpNorm_congr_ae hu) (eLpNorm_congr_ae hDu)

/-- Realizes a Dong–Li W¹,p pair in H¹ with both representatives retained. -/
theorem dongli_supplied_h1_realization {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d))) (hp : 2 ≤ p)
    {u : dongli_E d → ℝ} {Du : dongli_E d → dongli_E d}
    (hu : dongli_w1p d p Ω u Du) :
    ∃ v : ↥(Sobolev.h1_subspace Ω),
      (v.val.fst : dongli_E d → ℝ) =ᵐ[volume.restrict (Ω : Set (dongli_E d))] u ∧
      (v.val.snd : dongli_E d → dongli_E d) =ᵐ[
        volume.restrict (Ω : Set (dongli_E d))] Du := by
  apply section2_wp_h1_realization d Ω (ENNReal.ofReal p) hb _ u Du hu.2.2 hu.1 hu.2.1
  exact_mod_cast ENNReal.ofReal_le_ofReal hp

end PaperFormalization.Internal

end
