module
public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import PaperFormalization.Frozen.DongLiDualNorm
public import PaperFormalization.Frozen.DongLiW1p
public import PaperFormalization.Frozen.DongLiW1pNorm
public import PaperFormalization.Frozen.DongLiWeakIdentity
public import Mathlib.Topology.Connected.Basic
/-! Dong–Li, J. Funct. Anal. 281 (2021) 109167, Theorem 2.6, p. 8; setup pp. 2, 4–7.
Specialization: m = 1, A = I, κ a function of d; d ≥ 2.
Conventions used here, which differ slightly from the printed text:
Assumption 2.1(b) uses a chart with x = (0, x_d), −Mr < x_d ≤ 0, and its
downward-cylinder clause is read locally as the band B′_r × (−2Mr, −Mr);
Definition 2.5 and Assumption 2.1 share one pair (M, R₀); p > d/(d−1);
"domain" means connected; C^∞(Ω̄) means restrictions of ambient smooth functions;
W^{1/p}_{p′}(∂Ω) carries the Gagliardo–Slobodeckij norm with the L^{p′}(𝓗^{d−1})
term, and the datum is a boundary-local bounded functional on smooth tests with
the dual norm. -/
public section
namespace PaperFormalization.External
axiom dongli_thm26_identity :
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
end PaperFormalization.External
end
