module

public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHGapPaths
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Section 5 (Lemma 5.5): Theorem 3.1 for a given global `C¹` representative

`section5_s3_global_representative : s3_global_representative_statement`, a corollary of
Theorem 3.1 (taken as the hypothesis `section3_local_estimates_statement`): the gap
domain produced by Theorem 3.1 is the given `W` (`Opens.ext`), its `C¹` representative agrees a.e., hence
everywhere (both continuous), with the given `C¹` representative `V` on the open doubled patch, so
the two have the same derivative there and the sup norms / Hölder seminorms coincide. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The sup norm only sees the values on the set. -/
theorem section5_sg_supNorm_congr {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3SupNorm S f = section3SupNorm S g := by
  unfold section3SupNorm
  congr 1
  funext x
  rw [hfg x x.2]

/-- The Hölder seminorm only sees the values on the set. -/
theorem section5_sg_holderSeminorm_congr {d : ℕ} {F : Type*} [PseudoEMetricSpace F] (β : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3HolderSeminorm β S f = section3HolderSeminorm β S g := by
  unfold section3HolderSeminorm
  congr 1
  funext x
  rw [hfg x x.2]

/-- Two `C¹` representatives of the same function on an open set have the same derivative there. -/
theorem section5_sg_fderiv_eq_of_ae_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {V w : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContinuousOn V U)
    (hw : ContinuousOn w U) (hae : V =ᵐ[volume.restrict U] w) :
    ∀ x ∈ U, fderiv ℝ V x = fderiv ℝ w x := by
  have heq : Set.EqOn V w U := Measure.eqOn_open_of_ae_eq hae hU hV hw
  intro x hx
  exact (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq).fderiv_eq

/-- A clipped gap patch of an open set `W` is open. -/
theorem section5_sg_gapSet_isOpen {n : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    IsOpen (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ s) := by
  have hEq : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ s =
      (W : Set (EuclideanSpace ℝ (Fin n))) ∩ section3GapSet Set.univ a Q ε R h ξ s := by
    ext x
    simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and]
  rw [hEq]
  exact W.isOpen.inter (section5_uh_gap_set_isOpen a Q ε R h hh ξ s)

/-- A clipped gap patch of `U` lies in `U`. -/
theorem section5_sg_gapSet_subset {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (s : ℝ) : section3GapSet U a Q ε R h ξ s ⊆ U := fun _ hx => hx.1

/-- Theorem 3.1 for a given global `C¹` representative. -/
theorem section5_s3_global_representative : s3_global_representative_statement := by
  intro hS3 n hn β hβ hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C₁, hC₁, hS3γ⟩ := hS3 n hn β hβ hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨C₁, hC₁, fun γ hγ => ?_⟩
  obtain ⟨C₂, hC₂, hS3ε⟩ := hS3γ γ hγ
  refine ⟨C₂, hC₂, ?_⟩
  intro ε hε hεR a Q h hg W hb hl hW g u V hgH hrob hV hVu x₀ hx₀ ξ r hlegal N N₂ S G J eₙ L
  obtain ⟨W', hW', hb', hl', hS⟩ := hS3ε ε hε hεR a Q h hg
  have hWW : W' = W := TopologicalSpace.Opens.ext (hW'.trans hW.symm)
  subst hWW
  obtain ⟨w, hw1, hw2, hw3⟩ := hS g u hgH hrob x₀ hx₀ hlegal
  -- the doubled patch is open and lies in `W`
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hN₂o : IsOpen N₂ := section5_sg_gapSet_isOpen _ a Q ε R h hhc ξ (2 * r)
  have hNN₂ : N ⊆ N₂ := by
    rintro x ⟨h0, h1, h2, h3, h4⟩
    have hr0 : 0 ≤ r := by
      show 0 ≤ Real.sqrt (ε + ‖ξ‖ ^ 2) / 4
      positivity
    exact ⟨h0, h1, h2, h3, by linarith⟩
  -- `V` and the representative from Theorem 3.1 agree on the doubled patch, hence so do their derivatives
  have hVu₂ : V =ᵐ[volume.restrict N₂] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (section5_sg_gapSet_subset _ a Q ε R h ξ (2 * r)) hVu
  have hae : V =ᵐ[volume.restrict N₂] w := hVu₂.trans hw2.symm
  have hfd := section5_sg_fderiv_eq_of_ae_eq hN₂o
    (hV.continuousOn.mono (section5_sg_gapSet_subset _ a Q ε R h ξ (2 * r))) hw1.continuousOn hae
  have hsup : section3SupNorm N (fderiv ℝ V) = section3SupNorm N (fderiv ℝ w) :=
    section5_sg_supNorm_congr fun x hx => hfd x (hNN₂ hx)
  have hhol : section3HolderSeminorm β N (fderiv ℝ V) = section3HolderSeminorm β N (fderiv ℝ w) :=
    section5_sg_holderSeminorm_congr β fun x hx => hfd x (hNN₂ hx)
  have hsupn : section3SupNorm N₂ (fun x => fderiv ℝ V x eₙ) =
      section3SupNorm N₂ (fun x => fderiv ℝ w x eₙ) :=
    section5_sg_supNorm_congr fun x hx => by rw [hfd x hx]
  have hLeq : L = ENNReal.ofReal r * section3SupNorm N (fderiv ℝ w) +
      ENNReal.ofReal (r ^ (1 + (β : ℝ))) * section3HolderSeminorm β N (fderiv ℝ w) := by
    simp only [L]
    rw [hsup, hhol]
  obtain ⟨h1, h2⟩ := hw3
  refine ⟨?_, ?_⟩
  · rw [hLeq]
    exact h1
  · rw [hLeq, hsupn]
    exact h2

end PaperFormalization.Internal
