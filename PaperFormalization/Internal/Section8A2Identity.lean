module

public import PaperFormalization.Internal.Section8A2Face
public import PaperFormalization.Internal.Section8A2Phi
public import PaperFormalization.Internal.Section5UHVerticalIdentity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 8, the vertical bound: the variable boundary-layer identity

Copy of `section5_vd_face_identity` for `A52.s8LocalSol` (weak identity `section8_a2v_face_weak`, residual
`section8_a2v_face_Phi_integral`); the γ-free Green identity `section5_vd_face_green_c` and gradient swap
`section5_vd_face_grad_swap` are reused. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- The variable boundary-layer identity: the bump average of the variable face residual is the bulk pairing of the
layer test function with `∇V - c`. -/
theorem section8_a2v_face_identity (hn : 2 ≤ n) {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R)) {Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hΓc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball 0 R))
    {u : ↥(Sobolev.h1_subspace W)}
    (hsol : s8LocalSol n hn W hb hl a Q ε R Γ h g u)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))}
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {c : EuclideanSpace ℝ (Fin n)}
    (hcQ : Q.symm (WithLp.toLp 2 ((Q c).fst, (Q c).snd)) = c)
    (hβ : (Q c).snd = D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
    (hbτ : ∀ t, fderiv ℝ (h i) t (Q c).fst = D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))))
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    (hφc : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ)
    (hρ : 0 < ρ) (hρball : ‖t₀‖ + 2 * ρ < R / 2) {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) :
    ∫ t, φ t * (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        ((Γ i t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) =
      -(if i = 0 then (1 : ℝ) else -1) *
        ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
          fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
            ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x
            (gradient V x - c) := by
  have hcb : Metric.closedBall t₀ ρ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hφsR : tsupport φ ⊆ Metric.ball 0 R := hφs.trans hcb
  have hΨc := section5_vd_test_contDiff a Q (c := if i = 0 then ε / 2 else -ε / 2)
    (ς := if i = 0 then (1 : ℝ) else -1) (hgeom.1 i).2.2 hφc (section5VdLayer_contDiff δ) hφsR
  have hΨcs := section5_vd_layer_hasCompactSupport a Q hε hδ hgeom i hφsR
  have hDc : Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
            ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x c) :=
    ((hΨc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hΨcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L c) (by simp))
  obtain ⟨hint1, hid2⟩ := section8_a2v_face_weak hn hε hR hc₁ hgeom hW hsol hv hvu i hφc hφs hρ hρball hδ hδε
  have hGc := section5_vd_face_green_c hε hR hc₁ hgeom hW i D₀ hcQ hβ hbτ hφc hφsR hδ hδε
  have hΦint := section8_a2v_face_Phi_integral hε hR hc₁ hgeom hW hgc hΓc hv i D₀ hφc hφs hρ hρball
  have hsw := section5_vd_face_grad_swap hsnd hint1 hDc
  rw [hΦint, hsw, hGc]
  have hς2 : (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then (1 : ℝ) else -1) = 1 := by
    split_ifs <;> norm_num
  linear_combination (if i = 0 then (1 : ℝ) else -1) * hid2 - (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) - D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))) * φ t) * hς2

end PaperFormalization.Internal

end
