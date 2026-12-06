module

public import PaperFormalization.Internal.GT836FlatEstimateStatement
public import PaperFormalization.Internal.GT836FlatEstimateStep
public import PaperFormalization.Internal.GT836FlatEstimateLift
public import PaperFormalization.Internal.GT836FlatEstimateFinish
public import PaperFormalization.Internal.GT836FlatEstimateAbsorb
public import PaperFormalization.Internal.GT836InteriorHelpers
public import PaperFormalization.Internal.WeakGradientBasic

/-! # Flat conormal `C¹,β` estimate (`gt836_flat_conormal_estimate_statement`) -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Exactly `gt836_flat_conormal_estimate_statement`. -/
theorem gt836_flat_conormal_estimate : gt836_flat_conormal_estimate_statement := by
  intro hGT n hn j β hβ0 hβ1 s lam K hs hlam hK
  obtain ⟨C₁, hC₁, hlift⟩ := gt836_v10b_lift n j β hβ0 hβ1 s hs
  obtain ⟨CG, hCG, hstep⟩ := gt836_v10b_core_step hGT n hn j β hβ0 hβ1 lam K (s / 8) hlam hK
    (by positivity)
  refine ⟨Real.sqrt n * CG * (1 + C₁ + 2 * n * (1 + 3 * n * K * C₁)) + C₁ + 1, by positivity, ?_⟩
  intro E Ts H8 Hs A U DU qh hHs hell hAK hAjet hwg hUL hDUL hqc N hN hqN hid
  have hcj : Continuous fun z : E => z j := PiLp.continuous_apply 2 _ j
  -- truncation at the essential bound
  obtain ⟨Ut, hUtae, hUtb⟩ : ∃ Ut : E → ℝ, Ut =ᵐ[volume.restrict (Hs : Set E)] U ∧
      ∀ x, ENNReal.ofReal |Ut x| ≤ eLpNorm U ⊤ (volume.restrict (Hs : Set E)) := by
    by_cases hM : eLpNorm U ⊤ (volume.restrict (Hs : Set E)) = ⊤
    · exact ⟨U, EventuallyEq.rfl, fun x => by rw [hM]; exact le_top⟩
    · obtain ⟨Ut, hae, hsup⟩ :=
        gt836_truncation_rep (S := Set.univ) hUL.aestronglyMeasurable hM 1
      refine ⟨Ut, hae, fun x => ?_⟩
      rw [one_mul, one_mul] at hsup
      exact (le_iSup (fun y : (Set.univ : Set E) => ENNReal.ofReal |Ut y|) ⟨x, trivial⟩).trans hsup
  have hwg' : Sobolev.has_weak_gradient_on Hs Ut DU :=
    (has_weak_gradient_on_congr_ae hUtae.symm EventuallyEq.rfl).mp hwg
  have hUtL : MemLp Ut 2 (volume.restrict (Hs : Set E)) := (memLp_congr_ae hUtae).mpr hUL
  -- the normal lift of `-qh` on `B(0, s/2)`
  obtain ⟨w, hw, hwC, hwjet, hwn, hwsup, hdwsup⟩ := hlift qh N hN hqc hqN
  -- flux absorption and residual field on the half ball `W4 = B(0, 2(s/8))⁺`
  let W4 : TopologicalSpace.Opens E := ⟨{x ∈ Metric.ball (0 : E) (2 * (s / 8)) | 0 < x j},
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)⟩
  obtain ⟨hwgv, hvL, hDvL, hFL, hidv, hFj, hFb⟩ := gt836_v10b_absorb j β hβ0 hβ1 hs hK hN hC₁
    Hs hHs A Ut DU qh w hAK hAjet hwg' hUtL hDUL hqc hqN hid hw hwC hwjet hwn hwsup hdwsup W4 rfl
  -- reflection + GT core (sign-reflected coefficients and datum, empty boundary portion, GT input)
  obtain ⟨v, Dv, hvae, hvC, hvder, hjet⟩ := hstep s (by linarith) W4 rfl A
    (fun i x => (if i = j then -qh (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) else 0) -
      ∑ k, A i k x * (gradient w x) k)
    (fun x => Ut x - w x) (fun x => DU x - gradient w x) (N + 3 * n * K * (C₁ * N))
    (by positivity) hell hAK (fun y hy hyj i hi => (hAjet y ⟨hy, hyj⟩).2 i hi) hFj hFb
    hwgv hvL hDvL hFL hidv
  have hc : (n : ℝ) * (2 * (N + 3 * n * K * (C₁ * N))) = 2 * n * (1 + 3 * n * K * C₁) * N := by
    ring
  rw [hc] at hjet
  exact gt836_v10b_finish hn j β hs hCG hC₁ (by positivity) hN (Hs : Set E) hHs U Ut w v Dv
    hUtae hUtb hw hwC hwn hwsup hvae hvC hvder hjet

end PaperFormalization.Internal

end
