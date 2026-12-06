module

public import PaperFormalization.Internal.DongLiSuppliedH1Basic
public import Mathlib.Topology.Connected.Basic
import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.WeakGradientZeroConstant
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Energy uniqueness for the supplied H¹ Neumann solution. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Testing a difference pairing on a dense family suffices for energy uniqueness. -/
theorem dongli_supplied_h1_dense_energy {X H T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : X →L[ℝ] H) (e : T → X) (he : DenseRange e) (u v : X)
    (h : ∀ t, inner ℝ (G u) (G (e t)) = inner ℝ (G v) (G (e t))) :
    G u = G v
 := by
  let F : X →L[ℝ] ℝ := (innerSL ℝ (G u - G v)).comp G
  have hzero (t : T) : F (e t) = 0 := by
    change inner ℝ (G u - G v) (G (e t)) = 0
    rw [inner_sub_left, h t, sub_self]
  have hF : (F : X → ℝ) = fun _ => 0 :=
    he.equalizer F.continuous continuous_const (funext hzero)
  have hh : F (u - v) = 0 := congrArg (fun k : X → ℝ => k (u - v)) hF
  change inner ℝ (G u - G v) (G (u - v)) = 0 at hh
  rw [map_sub] at hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

/-- Equality of smooth Neumann identities identifies the H¹ gradient classes.
The proof extends the difference pairing to H¹ and tests against the difference. -/
theorem dongli_supplied_h1_gradient_unique {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d)))
    (hL : Geometry.has_lipschitz_boundary Ω)
    (u v : ↥(Sobolev.h1_subspace Ω))
    {f : Fin d → dongli_E d → ℝ} {g : dongli_E d → ℝ}
    {ℓ : dongli_boundary_datum d p Ω}
    (hu : dongli_weak_identity d p Ω f g ℓ u.val.snd)
    (hv : dongli_weak_identity d p Ω f g ℓ v.val.snd) :
    u.val.snd = v.val.snd := by
  let μ := volume.restrict (Ω : Set (dongli_E d))
  let P := ↥(Sobolev.h1_subspace Ω)
  let G : P →L[ℝ] Lp (dongli_E d) 2 μ :=
    (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace Ω).toSubmodule.subtypeL
  obtain ⟨e, he, -, hdense⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hb hL
  have hpair (w : P)
      (φ : TestFunction (⊤ : TopologicalSpace.Opens (dongli_E d)) ℝ ⊤) :
      inner ℝ (G w) (G (e φ)) =
        ∫ x, fderiv ℝ (φ : dongli_E d → ℝ) x (w.val.snd x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(he φ).2] with x hx
    change inner ℝ (w.val.snd x) ((e φ).val.snd x) = _
    rw [hx, real_inner_comm, inner_gradient_left]
  have hzero (φ : TestFunction (⊤ : TopologicalSpace.Opens (dongli_E d)) ℝ ⊤) :
      inner ℝ (G u) (G (e φ)) = inner ℝ (G v) (G (e φ)) := by
    let ψ : dongli_smooth_tests d := ⟨φ, φ.contDiff⟩
    have hsame := (hu ψ).trans (hv ψ).symm
    have hsame' :
        (∫ x, fderiv ℝ (φ : dongli_E d → ℝ) x (u.val.snd x) ∂μ) =
          ∫ x, fderiv ℝ (φ : dongli_E d → ℝ) x (v.val.snd x) ∂μ := neg_injective hsame
    rw [hpair u φ, hpair v φ]
    exact hsame'
  exact dongli_supplied_h1_dense_energy G e hdense u v hzero

/-- Energy uniqueness up to constants for H¹ solutions with the same data. -/
theorem dongli_supplied_h1_unique_mod_const {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d)))
    (hL : Geometry.has_lipschitz_boundary Ω)
    (hc : IsConnected (Ω : Set (dongli_E d)))
    (u v : ↥(Sobolev.h1_subspace Ω))
    {f : Fin d → dongli_E d → ℝ} {g : dongli_E d → ℝ}
    {ℓ : dongli_boundary_datum d p Ω}
    (hu : dongli_weak_identity d p Ω f g ℓ u.val.snd)
    (hv : dongli_weak_identity d p Ω f g ℓ v.val.snd) :
    ∃ k : ℝ, (fun x => u.val.fst x - v.val.fst x) =ᵐ[
      volume.restrict (Ω : Set (dongli_E d))] (fun _ => k) := by
  have hgrad := dongli_supplied_h1_gradient_unique hb hL u v hu hv
  have hz : (u - v).val.snd = 0 := by
    change u.val.snd - v.val.snd = 0
    exact sub_eq_zero.mpr hgrad
  have hweak : Sobolev.has_weak_gradient_on Ω
      ((u - v).val.fst : dongli_E d → ℝ) (fun _ => 0) := by
    apply (has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl _).mp (u - v).property
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨k, hk⟩ := exists_ae_eq_const_of_has_weak_gradient_on_zero hc hweak
  exact ⟨k, (Lp.coeFn_sub u.val.fst v.val.fst).symm.trans hk⟩

end PaperFormalization.Internal

end
