module

public import PaperFormalization.Internal.DongLiSuppliedH1Mean
public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import PaperFormalization.Frozen.DongLiDualNorm
public import Mathlib.Topology.Connected.Basic
import PaperFormalization.Internal.DongLiC1BetaGeometry

/-! Conditional Dong–Li Theorem 2.6 bridge for the actual supplied H¹ solution.
The Theorem 2.6 proposition is copied literally under a distinct Internal name and is used
only as a named premise. This module does not import an External module. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- The Dong–Li Theorem 2.6 proposition, used only as a premise. This is not the source theorem. -/
@[expose] def dongli_thm26_identity_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p M : ℝ),
    (d : ℝ) / ((d : ℝ) - 1) < p → 1 ≤ M →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ R₀ V : ℝ, ∃ N : ℝ, 0 < N ∧
      ∀ Ω : PaperFormalization.Internal.dongli_O d,
        Bornology.IsBounded (Ω : Set (PaperFormalization.Internal.dongli_E d)) →
        IsConnected (Ω : Set (PaperFormalization.Internal.dongli_E d)) →
        (MeasureTheory.volume (Ω : Set (PaperFormalization.Internal.dongli_E d))).toReal = V →
        PaperFormalization.Internal.dongli_lipschitz_domain d M R₀ Ω →
        PaperFormalization.Internal.dongli_assumption_identity d M R₀ θ₀ Ω →
        ∀ (f : Fin d → PaperFormalization.Internal.dongli_E d → ℝ)
          (g : PaperFormalization.Internal.dongli_E d → ℝ)
          (ℓ : PaperFormalization.Internal.dongli_boundary_datum d p Ω),
          (∀ i, MeasureTheory.MemLp (f i) (ENNReal.ofReal p)
            (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d)))) →
          MeasureTheory.MemLp g (ENNReal.ofReal (p * d / (p + d)))
            (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d))) →
          ℓ.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
              (E := PaperFormalization.Internal.dongli_E d) (c := (1 : ℝ))⟩ =
            (MeasureTheory.integral (μ := MeasureTheory.volume.restrict
              (Ω : Set (PaperFormalization.Internal.dongli_E d))) g) →
          ∃ (u : PaperFormalization.Internal.dongli_E d → ℝ)
            (Du : PaperFormalization.Internal.dongli_E d → PaperFormalization.Internal.dongli_E d),
            PaperFormalization.Internal.dongli_w1p d p Ω u Du ∧
            (MeasureTheory.integral (μ := MeasureTheory.volume.restrict
                (Ω : Set (PaperFormalization.Internal.dongli_E d))) u) = 0 ∧
            PaperFormalization.Internal.dongli_weak_identity d p Ω f g ℓ Du ∧
            PaperFormalization.Internal.dongli_w1p_norm d p Ω u Du ≤ ENNReal.ofReal N *
              ((Finset.univ.sum (fun i : Fin d => MeasureTheory.eLpNorm (f i) (ENNReal.ofReal p)
                (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d))))) +
              MeasureTheory.eLpNorm g (ENNReal.ofReal (p * d / (p + d)))
                (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d))) +
              PaperFormalization.Internal.dongli_dual_norm d p Ω ℓ) ∧
            (∀ (v : PaperFormalization.Internal.dongli_E d → ℝ)
              (Dv : PaperFormalization.Internal.dongli_E d → PaperFormalization.Internal.dongli_E d),
              PaperFormalization.Internal.dongli_w1p d p Ω v Dv →
              (MeasureTheory.integral (μ := MeasureTheory.volume.restrict
                (Ω : Set (PaperFormalization.Internal.dongli_E d))) v) = 0 →
              PaperFormalization.Internal.dongli_weak_identity d p Ω f g ℓ Dv →
              Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict
                (Ω : Set (PaperFormalization.Internal.dongli_E d)))) u v)

/-- The supplied H¹ solution, after subtracting its mean, satisfies the Theorem 2.6 W¹,p estimate. -/
theorem dongli_e1_to_supplied_h1 :
  ∀ (_hDongLi : dongli_thm26_identity_statement), ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ≥0), 0 < β → β < 1 →
    ∀ p : ℝ, 2 ≤ p → (d : ℝ) / ((d : ℝ) - 1) < p →
    ∀ Ω : dongli_O d, Bornology.IsBounded (Ω : Set (dongli_E d)) →
      IsConnected (Ω : Set (dongli_E d)) →
      PaperFormalization.Section2.section2_has_c1beta_boundary β Ω →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : ↥(PaperFormalization.Sobolev.h1_subspace Ω))
        (f : Fin d → dongli_E d → ℝ) (g : dongli_E d → ℝ)
        (ℓ : dongli_boundary_datum d p Ω),
        (∀ i, MemLp (f i) (ENNReal.ofReal p) (volume.restrict (Ω : Set (dongli_E d)))) →
        MemLp g (ENNReal.ofReal (p * d / (p + d)))
          (volume.restrict (Ω : Set (dongli_E d))) →
        ℓ.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
              (E := PaperFormalization.Internal.dongli_E d) (c := (1 : ℝ))⟩ = (∫ x in (Ω : Set (dongli_E d)), g x) →
        dongli_weak_identity d p Ω f g ℓ (u.val.snd : dongli_E d → dongli_E d) →
        let c := (volume (Ω : Set (dongli_E d))).toReal⁻¹ *
          (∫ x in (Ω : Set (dongli_E d)), u.val.fst x)
        dongli_w1p d p Ω (fun x => u.val.fst x - c) u.val.snd ∧
        dongli_w1p_norm d p Ω (fun x => u.val.fst x - c) u.val.snd ≤ ENNReal.ofReal C *
          ((∑ i : Fin d, eLpNorm (f i) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (dongli_E d)))) +
          eLpNorm g (ENNReal.ofReal (p * d / (p + d)))
            (volume.restrict (Ω : Set (dongli_E d))) + dongli_dual_norm d p Ω ℓ) := by
  intro hE1 d hd β hβ hβ1 p hp hpd Ω hb hc hΩ
  exact (dongli_c1beta_geometry d hd β hβ hβ1 Ω hb hΩ).elim fun M hM =>
    (hE1 d hd p M hpd hM.1).elim fun θ hθ =>
      (hM.2 θ hθ.1).elim fun R hR =>
        (hθ.2 R (volume (Ω : Set (dongli_E d))).toReal).elim fun C hC => by
          refine ⟨C, hC.1, ?_⟩
          intro u f g ℓ hf hg hcompat hu
          exact (hC.2 Ω hb hc rfl hR.1 hR.2 f g ℓ hf hg hcompat).elim fun v hv =>
            hv.elim fun Dv hv => by
              have ht := dongli_supplied_h1_transfer hb hp
                (dongli_supplied_h1_lipschitz hΩ) hc u hu hv.1 hv.2.1 hv.2.2.1
              exact ⟨ht.1, ht.2.trans_le hv.2.2.2.1⟩

end PaperFormalization.Internal

end
