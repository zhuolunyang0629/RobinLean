module

public import PaperFormalization.Internal.GT836FlatEstimateCore
public import PaperFormalization.Internal.GT836FlatEstimateReflect
public import PaperFormalization.Internal.GT836Reflection

/-! # Flat conormal estimate, helper: even reflection + reflected `C^β` bounds + GT core on `B(0,2ρ)` -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Reflection + GT core: the even reflection of a solution of the flat problem without flux on
`W = B(0,2ρ)⁺` (divergence datum `F`, normal component vanishing on the plane) has a `C¹,β`
representative on `B(0,2ρ)` with the GT estimate on `B(0,ρ)`. -/
theorem gt836_v10b_core_step (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n)
    (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (lam K ρ : ℝ) (hlam : 0 < lam) (hK : 0 < K)
    (hρ : 0 < ρ) :
    ∃ CG : ℝ, 0 < CG ∧
    ∀ (s : ℝ), 2 * ρ < s →
    ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (W : Set (EuclideanSpace ℝ (Fin n))) =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) | 0 < x j} →
    ∀ (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (MF : ℝ), 0 ≤ MF →
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, A i k y * ξ i * ξ k) →
    (∀ i k : Fin n, (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ENNReal.ofReal |A i k x|) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => A i k x) ≤
        ENNReal.ofReal K) →
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 →
      ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) →
    (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), y j = 0 → F j y = 0) →
    (∀ i : Fin n,
      (⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) | 0 ≤ y j},
          ENNReal.ofReal |F i x|) +
        eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) |
          0 ≤ y j} => F i x) ≤ ENNReal.ofReal MF) →
    Sobolev.has_weak_gradient_on W u Du →
    MemLp u 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
    MemLp Du 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
    (∀ i, MemLp (F i) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))))) →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) →
      (∫ x, (∑ i, ∑ k, A i k x * Du x k * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, (∑ i, F i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))]
        (fun x => u (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)))) ∧
      ContDiffOn ℝ 1 v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ),
        HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal |v x|) +
          (⨆ i : Fin n, ⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal |Dv x i|) +
          (⨆ i : Fin n, eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ =>
            Dv x i)) ≤
        ENNReal.ofReal CG *
          ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ENNReal.ofReal
              |u (if 0 ≤ x.1 j then x.1 else
                (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) :
                  EuclideanSpace ℝ (Fin n)))|) +
            ENNReal.ofReal (n * (2 * MF))) := by
  obtain ⟨CG, hCG, hcore⟩ := gt836_v10b_gt_core hGT n hn β hβ0 hβ1 lam (2 * K) ρ hlam
    (by positivity) hρ
  refine ⟨CG, hCG, ?_⟩
  intro s hρs W hW A F u Du MF hMF hell hAK hAjet hFj hFb hwg hu hDu hFL hid
  have hcj : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
  have hWball : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 (2 * ρ) := by
    rw [hW]
    exact fun x hx => hx.1
  have hWs : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 s :=
    hWball.trans (Metric.ball_subset_ball hρs.le)
  have hWm : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen.measurableSet
  have hAcont : ∀ i k, ContinuousOn (A i k) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) :=
    fun i k => gt836_v10b_continuousOn_of_eHolderNorm β hβ0 (A i k)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_self).trans (hAK i k)))
  have hAbd : ∀ i k, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, |A i k x| ≤ K := by
    intro i k x hx
    have h1 : ENNReal.ofReal |A i k x| ≤ ENNReal.ofReal K :=
      (le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => ENNReal.ofReal |A i k y|)
        ⟨x, hx⟩).trans ((le_self_add).trans (hAK i k))
    exact (ENNReal.ofReal_le_ofReal_iff hK.le).1 h1
  have hAinf : ∀ i k, MemLp (A i k) ⊤ (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun i k => memLp_top_of_bound (((hAcont i k).mono hWs).aestronglyMeasurable hWm) K
      (ae_restrict_of_forall_mem hWm fun x hx => by
        rw [Real.norm_eq_abs]
        exact hAbd i k x (hWs hx))
  obtain ⟨hue, hueL, hDeL, hide⟩ := gt836_reflection_weak_equation n j (2 * ρ) (by positivity)
    W hW u Du A F (fun _ => 0) hwg hu hDu hAinf hFL MemLp.zero
    (fun ψ h1 h2 h3 => by rw [hid ψ h1 h2 h3]; simp)
  have hfold : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ),
      (if 0 ≤ x j then x else (WithLp.toLp 2 (fun i => if i = j then -x i else x i) :
        EuclideanSpace ℝ (Fin n))) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (gt836_v10b_fold_norm_le j x).trans_lt (hx.trans hρs)
  have hcoef := gt836_v10b_reflected_coeff j β hβ0 hβ1 hρ hρs A hAK hAjet
  obtain ⟨hdc, hdn⟩ := gt836_v10b_reflected_datum j β hβ0 hβ1 hρ hMF F hFj hFb
  obtain ⟨v, Dv, hvae, hvC, hvder, hjet⟩ := hcore
    (fun i k x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
      (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
        A i k (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))
    (fun i x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
        F i (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))
    _ _ (fun i k => (hcoef i k).1) (fun i k => (hcoef i k).2)
    (fun x hx ξ => gt836_v10b_reflected_elliptic j lam (x j) _ (hell _ (hfold x hx)) ξ)
    hdc (lt_of_le_of_lt hdn ENNReal.ofReal_lt_top) hue hueL hDeL
    (fun ψ h1 h2 h3 => (hide ψ h1 h2 h3).trans (by simp))
  exact ⟨v, Dv, hvae, hvC, hvder,
    hjet.trans (gt836_v10b_mul_le_mul_left (add_le_add le_rfl hdn) _)⟩

end PaperFormalization.Internal

end
