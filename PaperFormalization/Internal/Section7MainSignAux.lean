module

public import PaperFormalization.Internal.Section7MainStatementsGeo

/-! # Theorem 1.2 (Section 7): pointwise linear bounds (Section7MainSignAux)

Closure lemmas: an a.e. one-sided bound on an open set `S ∩ {0 < F}` for a function continuous on `T ⊇ S` extends pointwise to the closure; approximation of boundary points by points with `F > 0` (open sets, balls centred on `{x₁ = 0}`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_sign_closure_le {n : ℕ} {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hST : S ⊆ T) {F f g : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F) (hg : Continuous g)
    (hf : ContinuousOn f T)
    (hae : ∀ᵐ y ∂volume.restrict S, 0 < F y → g y ≤ f y)
    {x : EuclideanSpace ℝ (Fin n)} (hxT : x ∈ T) (hx : x ∈ closure (S ∩ {y | 0 < F y})) :
    g x ≤ f x := by
  have hae' : ∀ᵐ y ∂volume, y ∈ S → (0 < F y → g y ≤ f y) :=
    (ae_restrict_iff' hS.measurableSet).1 hae
  have hsO : IsOpen (S ∩ {y | 0 < F y}) := hS.inter (isOpen_lt continuous_const hF)
  have hsT : S ∩ {y | 0 < F y} ⊆ T := Set.inter_subset_left.trans hST
  have hW : IsOpen ((S ∩ {y | 0 < F y}) ∩ (fun y => f y - g y) ⁻¹' Set.Iio 0) :=
    ((hf.mono hsT).sub hg.continuousOn).isOpen_inter_preimage hsO isOpen_Iio
  have hnull : volume ((S ∩ {y | 0 < F y}) ∩ (fun y => f y - g y) ⁻¹' Set.Iio 0) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae')
    rintro y ⟨⟨hyS, hyF⟩, hyl⟩
    intro h
    have := h hyS hyF
    simp only [Set.mem_preimage, Set.mem_Iio] at hyl
    linarith
  have hempty := (hW.measure_eq_zero_iff volume).1 hnull
  have hpt : ∀ y ∈ S ∩ {y | 0 < F y}, g y ≤ f y := by
    intro y hy
    by_contra hlt
    have : y ∈ (S ∩ {y | 0 < F y}) ∩ (fun y => f y - g y) ⁻¹' Set.Iio 0 :=
      ⟨hy, by simp only [Set.mem_preimage, Set.mem_Iio]; linarith [not_le.1 hlt]⟩
    rw [hempty] at this
    exact this
  have hne : (𝓝[S ∩ {y | 0 < F y}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto f (𝓝[S ∩ {y | 0 < F y}] x) (𝓝 (f x)) :=
    (hf x hxT).mono hsT
  have h2 : Tendsto g (𝓝[S ∩ {y | 0 < F y}] x) (𝓝 (g x)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h2 h1 (eventually_nhdsWithin_of_forall hpt)


theorem section7_sign_mem_closure_open {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hFw : ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ), F (y + s • w) = F y + s)
    {x : EuclideanSpace ℝ (Fin n)} (hxS : x ∈ S) (hFx : 0 ≤ F x) :
    x ∈ closure (S ∩ {y | 0 < F y}) := by
  have hc : Tendsto (fun s : ℝ => x + s • w) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hc.eventually (hS.mem_nhds hxS), self_mem_nhdsWithin] with s hs hs0
  refine ⟨hs, ?_⟩
  have hs0' : (0 : ℝ) < s := hs0
  show 0 < F (x + s • w)
  rw [hFw]
  linarith

theorem section7_sign_mem_closure_ball {n : ℕ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (i : Fin n)
    {c x : EuclideanSpace ℝ (Fin n)} (hc : c i = 0) (hx : x ∈ closure (Metric.ball c 1))
    (hFx : 0 ≤ σ * x i) :
    x ∈ closure (Metric.ball c 1 ∩ {y | 0 < σ * y i}) := by
  have hxc : dist x c ≤ 1 := by
    have := Metric.closure_ball_subset_closedBall hx
    simpa using this
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ) with he
  have hw : ‖σ • e‖ = 1 := by
    rcases hσ with rfl | rfl <;> simp [e]
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun s => (1 - s) • x + s • c + (s / 2) • (σ • e)
  have hpc : Continuous p := by fun_prop
  have hp : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto p (𝓝 0) (𝓝 (p 0)) := hpc.tendsto 0
    simpa [p] using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hp ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have h1 : p s - c = (1 - s) • (x - c) + (s / 2) • (σ • e) := by
      simp only [p]; module
    rw [h1]
    calc ‖(1 - s) • (x - c) + (s / 2) • (σ • e)‖
        ≤ ‖(1 - s) • (x - c)‖ + ‖(s / 2) • (σ • e)‖ := norm_add_le _ _
      _ = (1 - s) * dist x c + s / 2 := by
          rw [norm_smul, norm_smul, hw, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 - s),
            Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ s / 2), ← dist_eq_norm x c]
          ring
      _ < 1 := by nlinarith
  · show 0 < σ * p s i
    have hpi : p s i = (1 - s) * x i + s / 2 * σ := by
      simp [p, e, hc]
    rw [hpi]
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hFx ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) hFx]
    · simp only [neg_mul, one_mul] at hFx ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) hFx]

end PaperFormalization.Internal

end
