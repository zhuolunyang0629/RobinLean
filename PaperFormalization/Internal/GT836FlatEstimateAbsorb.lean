module

public import PaperFormalization.Internal.GT836FlatEstimateNorm
public import PaperFormalization.Internal.GT836Absorb
public import PaperFormalization.Internal.GT836ResidualField
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.WeakGradientBasic

/-! # Flat estimate helper: flux absorption on `B(0,2(s/8))` and residual field on `B(0,s/2)` with the `L²` integrability needed by the reflection -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- A function continuous and bounded on `S` is `L²` on a finite-measure measurable `W ⊆ S`. -/
theorem gt836_v10b_memLp_of_cont {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {S W : Set (EuclideanSpace ℝ (Fin n))} (hWS : W ⊆ S) (hW : MeasurableSet W)
    (hWf : volume W ≠ ⊤) (f : EuclideanSpace ℝ (Fin n) → F) (M : ℝ) (hc : ContinuousOn f S)
    (hb : ∀ x ∈ S, ‖f x‖ ≤ M) : MemLp f 2 (volume.restrict W) := by
  haveI : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWf
  exact MemLp.of_bound ((hc.mono hWS).aestronglyMeasurable hW) M
    (ae_restrict_of_forall_mem hW fun x hx => hb x (hWS hx))

/-- A function with finite GT `C^β` quantity on `S` is `L²` on a finite-measure `W ⊆ S`. -/
theorem gt836_v10b_memLp_of_c0 {n : ℕ} (β : ℝ≥0) (hβ0 : 0 < β)
    {S W : Set (EuclideanSpace ℝ (Fin n))} (hWS : W ⊆ S) (hW : MeasurableSet W)
    (hWf : volume W ≠ ⊤) (f : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm β (fun x : S => f x) ≤
      ENNReal.ofReal M) : MemLp f 2 (volume.restrict W) := by
  refine gt836_v10b_memLp_of_cont hWS hW hWf f M
    (gt836_v10b_continuousOn_of_eHolderNorm β hβ0 f
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hf))) fun x hx => ?_
  have h1 : ENNReal.ofReal |f x| ≤ ENNReal.ofReal M :=
    (le_iSup (fun y : S => ENNReal.ofReal |f y|) ⟨x, hx⟩).trans (le_self_add.trans hf)
  rw [Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h1

/-- Flux absorption on `B(0, 2(s/8))` and residual field on `B(0, s/2)`, with the integrability needed by the reflection. -/
theorem gt836_v10b_absorb {n : ℕ} (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    {s K N C₁ : ℝ} (hs : 0 < s) (hK : 0 < K) (hN : 0 ≤ N) (hC₁ : 0 < C₁)
    (Hs : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hHs : (Hs : Set (EuclideanSpace ℝ (Fin n))) =
      {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | 0 < y j})
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (Ut : EuclideanSpace ℝ (Fin n) → ℝ)
    (DU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (qh w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hAK : ∀ i k : Fin n,
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ENNReal.ofReal |A i k x|) +
        eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => A i k x) ≤
          ENNReal.ofReal K)
    (hAjet : ∀ y ∈ {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0},
      A j j y = 1 ∧ ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0)
    (hwg : Sobolev.has_weak_gradient_on Hs Ut DU)
    (hUL : MemLp Ut 2 (volume.restrict (Hs : Set (EuclideanSpace ℝ (Fin n)))))
    (hDUL : MemLp DU 2 (volume.restrict (Hs : Set (EuclideanSpace ℝ (Fin n)))))
    (hqc : ContinuousOn qh {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0})
    (hqN : (⨆ x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0},
        ENNReal.ofReal |qh x|) +
      eHolderNorm β (fun x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} =>
        qh x) ≤ ENNReal.ofReal N)
    (hid : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s →
      (∫ y, (∑ i, ∑ k, A i k y * DU y k * (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Hs : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0})
    (hw : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), DifferentiableAt ℝ w x)
    (hwC : ContDiffOn ℝ 1 w (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2)))
    (hwjet : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), x j = 0 →
      w x = 0 ∧ ∀ i : Fin n,
        (fderiv ℝ w x) (PiLp.single 2 i (1 : ℝ)) = if i = j then -qh x else 0)
    (hwn : Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
      ⟨w, hw⟩ ≤ ENNReal.ofReal (C₁ * N))
    (hwsup : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), |w x| ≤ C₁ * N)
    (hdwsup : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), ‖fderiv ℝ w x‖ ≤ C₁ * N)
    (W4 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW4 : (W4 : Set (EuclideanSpace ℝ (Fin n))) =
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) | 0 < x j}) :
    let F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x =>
      (if i = j then -qh (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) else 0) -
        ∑ k, A i k x * (gradient w x) k
    Sobolev.has_weak_gradient_on W4 (fun x => Ut x - w x) (fun x => DU x - gradient w x) ∧
    MemLp (fun x => Ut x - w x) 2 (volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n)))) ∧
    MemLp (fun x => DU x - gradient w x) 2
      (volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ i, MemLp (F i) 2 (volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n))))) ∧
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) →
      (∫ x, (∑ i, ∑ k, A i k x * (DU x - gradient w x) k * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, (∑ i, F i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)), y j = 0 → F j y = 0) ∧
    (∀ i : Fin n,
      (⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) | 0 ≤ y j},
          ENNReal.ofReal |F i x|) +
        eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) |
          0 ≤ y j} => F i x) ≤ ENNReal.ofReal (N + 3 * n * K * (C₁ * N))) := by
  intro F
  have hcj : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
  have hAcont : ∀ i k, ContinuousOn (A i k) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) :=
    fun i k => gt836_v10b_continuousOn_of_eHolderNorm β hβ0 (A i k)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_self).trans (hAK i k)))
  have hAbd : ∀ i k, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖A i k x‖ ≤ K := by
    intro i k x hx
    have h1 : ENNReal.ofReal |A i k x| ≤ ENNReal.ofReal K :=
      (le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => ENNReal.ofReal |A i k y|)
        ⟨x, hx⟩).trans ((le_self_add).trans (hAK i k))
    rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hK.le).1 h1
  have hW4ball : (W4 : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 (2 * (s / 8)) := by
    rw [hW4]
    exact fun x hx => hx.1
  have hW4s2 : (W4 : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 (s / 2) :=
    hW4ball.trans (Metric.ball_subset_ball (by linarith))
  have hW4s : (W4 : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 s :=
    hW4ball.trans (Metric.ball_subset_ball (by linarith))
  have hW4Hs : W4 ≤ Hs := by
    intro x hx
    have hx' : x ∈ (W4 : Set (EuclideanSpace ℝ (Fin n))) := hx
    have hx'' := hx'
    rw [hW4] at hx''
    show x ∈ (Hs : Set (EuclideanSpace ℝ (Fin n)))
    rw [hHs]
    exact ⟨hW4s hx', hx''.2⟩
  have hmeasW4 : volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Hs : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono hW4Hs le_rfl
  have hW4m : MeasurableSet (W4 : Set (EuclideanSpace ℝ (Fin n))) := W4.isOpen.measurableSet
  have hW4f : volume (W4 : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
    ((measure_mono hW4ball).trans_lt measure_ball_lt_top).ne
  have hAinf : ∀ i k, MemLp (A i k) ⊤ (volume.restrict (W4 : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun i k => memLp_top_of_bound (((hAcont i k).mono hW4s).aestronglyMeasurable hW4m) K
      (ae_restrict_of_forall_mem hW4m fun x hx => hAbd i k x (hW4s hx))
  have hidHs := hid
  rw [hHs] at hidHs
  have hclT4 : closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) | x j = 0} ⊆
      {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} := by
    have hsub : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) | x j = 0} ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) ∩
          {x : EuclideanSpace ℝ (Fin n) | x j = 0} :=
      fun x hx => ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
    refine (closure_minimal hsub
      (Metric.isClosed_closedBall.inter (isClosed_eq hcj continuous_const))).trans ?_
    rintro x ⟨hx1, hx2⟩
    exact ⟨Metric.closedBall_subset_ball (by linarith) hx1, hx2⟩
  obtain ⟨hwgv, hidv⟩ := gt836_absorb_flux n j (2 * (s / 8)) (by positivity) W4 hW4 Ut DU A qh
    (has_weak_gradient_on_mono hwg hW4Hs) (hUL.mono_measure hmeasW4)
    (hDUL.mono_measure hmeasW4) hAinf (hqc.mono hclT4)
    (by
      rw [hW4]
      exact gt836_v10b_restrict_identity j (s := s) (ρ := 2 * (s / 8)) (by linarith) A DU qh
        hidHs) w
    (hwC.mono (Metric.ball_subset_ball (by linarith)))
  have hT2 : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) | x j = 0} ⊆
      {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} :=
    fun y hy => ⟨Metric.ball_subset_ball (by linarith) hy.1, hy.2⟩
  obtain ⟨hFj, hFb⟩ := gt836_residual_field n j β hβ0 hβ1 (s / 2) (by positivity) A qh w K N
    (C₁ * N) hK.le hN (by positivity)
    (fun y hy => ⟨(hAjet y (hT2 hy)).1, fun k hk => ((hAjet y (hT2 hy)).2 k hk).2⟩)
    (fun i k => (gt836_v10b_c0_mono β (Metric.ball_subset_ball (by linarith)) (A i k)).trans
      (hAK i k))
    ((gt836_v10b_c0_mono β hT2 qh).trans hqN) hw hwC
    (fun y hy i => (hwjet y hy.1 hy.2).2 i) hwn
  have hHs2 : (W4 : Set (EuclideanSpace ℝ (Fin n))) ⊆
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) | 0 ≤ x j} := by
    intro x hx
    have hx' := hx
    rw [hW4] at hx'
    exact ⟨hW4s2 hx, hx'.2.le⟩
  have hS8H : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 8)) | 0 ≤ y j} ⊆
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) | 0 ≤ x j} :=
    fun y hy => ⟨Metric.closedBall_subset_ball (by linarith) hy.1, hy.2⟩
  have hgradc : ContinuousOn (gradient w) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hwC.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  refine ⟨hwgv, (hUL.mono_measure hmeasW4).sub
      (gt836_v10b_memLp_of_cont hW4s2 hW4m hW4f w (C₁ * N) hwC.continuousOn
        fun x hx => by rw [Real.norm_eq_abs]; exact hwsup x hx),
    (hDUL.mono_measure hmeasW4).sub
      (gt836_v10b_memLp_of_cont hW4s2 hW4m hW4f (gradient w) (C₁ * N) hgradc
        fun x hx => by rw [gradient, LinearIsometryEquiv.norm_map]; exact hdwsup x hx),
    fun i => gt836_v10b_memLp_of_c0 β hβ0 hHs2 hW4m hW4f (F i) (by positivity) (hFb i),
    hidv,
    fun y hy hyj => hFj y ⟨Metric.closedBall_subset_ball (by linarith) hy, hyj⟩,
    fun i => (gt836_v10b_c0_mono β hS8H (F i)).trans (hFb i)⟩

end PaperFormalization.Internal

end
