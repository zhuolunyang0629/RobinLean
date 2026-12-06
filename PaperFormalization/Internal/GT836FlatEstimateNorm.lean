module

public import PaperFormalization.Internal.GT836FlatEstimateFold
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Flat estimate helpers: norm bookkeeping (vector data norm, `section2C1BetaNorm` monotonicity and triangle inequality, localisation of the flat identity) -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- The Euclidean norm is at most the `ℓ¹` norm. -/
theorem gt836_v10b_norm_toLp_le {n : ℕ} (c : Fin n → ℝ) :
    ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n))‖ ≤ ∑ i, |c i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |c i|)
    (fun i _ => abs_nonneg _)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Vector Hölder data norm from component bounds. -/
theorem gt836_v10b_vec_holder_le {n : ℕ} {X : Type*} [MetricSpace X] (β : ℝ≥0)
    (f : Fin n → X → ℝ) :
    (⨆ x : X, ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖) +
        eHolderNorm β (fun x : X => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))) ≤
      ∑ i, ((⨆ x : X, ENNReal.ofReal |f i x|) + eHolderNorm β (f i)) := by
  rw [Finset.sum_add_distrib]
  gcongr
  · refine iSup_le fun x => ?_
    calc ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))‖
        ≤ ENNReal.ofReal (∑ i, |f i x|) := ENNReal.ofReal_le_ofReal (gt836_v10b_norm_toLp_le _)
      _ = ∑ i, ENNReal.ofReal |f i x| :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)
      _ ≤ ∑ i, ⨆ x : X, ENNReal.ofReal |f i x| :=
          Finset.sum_le_sum fun i _ => le_iSup (fun x : X => ENNReal.ofReal |f i x|) x
  · by_cases htop : ∀ i, eHolderNorm β (f i) ≠ ⊤
    · have hH : ∀ i, HolderWith (nnHolderNorm β (f i)) β (f i) :=
        fun i => (eHolderNorm_ne_top.1 (htop i)).holderWith
      have hF : HolderWith (∑ i, nnHolderNorm β (f i)) β
          (fun x : X => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))) := by
        intro x y
        rw [edist_dist, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
        have hd : dist (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 (fun i => f i y)) ≤ ∑ i, |f i x - f i y| := by
          rw [dist_eq_norm, ← WithLp.toLp_sub]
          exact gt836_v10b_norm_toLp_le _
        calc ENNReal.ofReal (dist (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))
              (WithLp.toLp 2 (fun i => f i y)))
            ≤ ENNReal.ofReal (∑ i, |f i x - f i y|) := ENNReal.ofReal_le_ofReal hd
          _ = ∑ i, edist (f i x) (f i y) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [edist_dist, Real.dist_eq]
          _ ≤ ∑ i, (nnHolderNorm β (f i) : ℝ≥0∞) * edist x y ^ (β : ℝ) :=
              Finset.sum_le_sum fun i _ => hH i x y
      calc eHolderNorm β _ ≤ ((∑ i, nnHolderNorm β (f i) : ℝ≥0) : ℝ≥0∞) := hF.eHolderNorm_le
        _ = ∑ i, eHolderNorm β (f i) := by
          rw [ENNReal.ofNNReal_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (eHolderNorm_ne_top.1 (htop i)).coe_nnHolderNorm_eq_eHolderNorm
    · push_neg at htop
      obtain ⟨i, hi⟩ := htop
      have : ∑ i, eHolderNorm β (f i) = ⊤ :=
        ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, hi⟩
      rw [this]
      exact le_top

/-- Hölder norms on a subset are at most those on a superset. -/
theorem gt836_v10b_eHolderNorm_mono {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (β : ℝ≥0) (f : X → Y) {S T : Set X} (hST : S ⊆ T) :
    eHolderNorm β (fun x : S => f x) ≤ eHolderNorm β (fun x : T => f x) :=
  gt836_v10b_eHolderNorm_comp_le β (fun x : T => f x) (fun x : S => (⟨x.1, hST x.2⟩ : T))
    (fun _ _ => le_rfl)

/-- Suprema over a subset are at most those over a superset. -/
theorem gt836_v10b_iSup_mono {X : Type*} (g : X → ℝ≥0∞) {S T : Set X} (hST : S ⊆ T) :
    (⨆ x : S, g x) ≤ ⨆ x : T, g x :=
  iSup_le fun x => le_iSup (fun y : T => g y) ⟨x.1, hST x.2⟩

/-- `section2C1BetaNorm` is monotone in the set. -/
theorem gt836_v10b_section2C1BetaNorm_mono {n : ℕ} (β : ℝ≥0)
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hS : ∀ x ∈ S, DifferentiableAt ℝ v x) (hT : ∀ x ∈ T, DifferentiableAt ℝ v x) :
    Section2.section2C1BetaNorm β S ⟨v, hS⟩ ≤ Section2.section2C1BetaNorm β T ⟨v, hT⟩ := by
  unfold Section2.section2C1BetaNorm Section3.section3SupNorm Section3.section3HolderSeminorm
  gcongr
  · exact gt836_v10b_iSup_mono (fun x => ENNReal.ofReal ‖v x‖) hST
  · exact gt836_v10b_iSup_mono (fun x => ENNReal.ofReal ‖fderiv ℝ v x‖) hST
  · exact gt836_v10b_eHolderNorm_mono β (fderiv ℝ v) hST

/-- Triangle inequality for `section2C1BetaNorm`. -/
theorem gt836_v10b_section2C1BetaNorm_add_le {n : ℕ} (β : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (v w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v x) (hw : ∀ x ∈ S, DifferentiableAt ℝ w x)
    (hvw : ∀ x ∈ S, DifferentiableAt ℝ (fun y => v y + w y) x) :
    Section2.section2C1BetaNorm β S ⟨fun y => v y + w y, hvw⟩ ≤
      Section2.section2C1BetaNorm β S ⟨v, hv⟩ + Section2.section2C1BetaNorm β S ⟨w, hw⟩ := by
  unfold Section2.section2C1BetaNorm Section3.section3SupNorm Section3.section3HolderSeminorm
  have hd : ∀ x : S, fderiv ℝ (fun y => v y + w y) x = fderiv ℝ v x + fderiv ℝ w x :=
    fun x => fderiv_add (hv x.1 x.2) (hw x.1 x.2)
  have h1 : (⨆ x : S, ENNReal.ofReal ‖v x + w x‖) ≤
      (⨆ x : S, ENNReal.ofReal ‖v x‖) + ⨆ x : S, ENNReal.ofReal ‖w x‖ := by
    refine iSup_le fun x => ?_
    calc ENNReal.ofReal ‖v x + w x‖ ≤ ENNReal.ofReal (‖v x‖ + ‖w x‖) :=
          ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ENNReal.ofReal ‖v x‖ + ENNReal.ofReal ‖w x‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := add_le_add (le_iSup (fun y : S => ENNReal.ofReal ‖v y‖) x)
          (le_iSup (fun y : S => ENNReal.ofReal ‖w y‖) x)
  have h2 : (⨆ x : S, ENNReal.ofReal ‖fderiv ℝ (fun y => v y + w y) x‖) ≤
      (⨆ x : S, ENNReal.ofReal ‖fderiv ℝ v x‖) + ⨆ x : S, ENNReal.ofReal ‖fderiv ℝ w x‖ := by
    refine iSup_le fun x => ?_
    rw [hd x]
    calc ENNReal.ofReal ‖fderiv ℝ v x + fderiv ℝ w x‖ ≤
          ENNReal.ofReal (‖fderiv ℝ v x‖ + ‖fderiv ℝ w x‖) :=
          ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ENNReal.ofReal ‖fderiv ℝ v x‖ + ENNReal.ofReal ‖fderiv ℝ w x‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := add_le_add (le_iSup (fun y : S => ENNReal.ofReal ‖fderiv ℝ v y‖) x)
          (le_iSup (fun y : S => ENNReal.ofReal ‖fderiv ℝ w y‖) x)
  have h3 : eHolderNorm β (fun x : S => fderiv ℝ (fun y => v y + w y) x) ≤
      eHolderNorm β (fun x : S => fderiv ℝ v x) + eHolderNorm β (fun x : S => fderiv ℝ w x) := by
    have : (fun x : S => fderiv ℝ (fun y => v y + w y) x) =
        (fun x : S => fderiv ℝ v x) + (fun x : S => fderiv ℝ w x) := by
      funext x
      exact hd x
    rw [this]
    exact eHolderNorm_add_le
  calc _ ≤ ((⨆ x : S, ENNReal.ofReal ‖v x‖) + ⨆ x : S, ENNReal.ofReal ‖w x‖) +
        ((⨆ x : S, ENNReal.ofReal ‖fderiv ℝ v x‖) + ⨆ x : S, ENNReal.ofReal ‖fderiv ℝ w x‖) +
        (eHolderNorm β (fun x : S => fderiv ℝ v x) + eHolderNorm β (fun x : S => fderiv ℝ w x)) :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Final constant bookkeeping for the flat estimate. -/
theorem gt836_v10b_final_arith (M : ℝ≥0∞) {r CG C₁ c₂ N : ℝ} (hr : 0 ≤ r) (hCG : 0 ≤ CG)
    (hC₁ : 0 ≤ C₁) (hc₂ : 0 ≤ c₂) (hN : 0 ≤ N) :
    ENNReal.ofReal r * (ENNReal.ofReal CG * ((M + ENNReal.ofReal (C₁ * N)) + ENNReal.ofReal (c₂ * N))) +
        ENNReal.ofReal (C₁ * N) ≤
      ENNReal.ofReal (r * CG * (1 + C₁ + c₂) + C₁ + 1) * (M + ENNReal.ofReal N) := by
  have hpos : 0 < r * CG * (1 + C₁ + c₂) + C₁ + 1 := by positivity
  by_cases hM : M = ⊤
  · rw [hM]
    simp only [top_add]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  · rw [← ENNReal.ofReal_toReal hM]
    have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have hC₁N : 0 ≤ C₁ * N := mul_nonneg hC₁ hN
    have hc₂N : 0 ≤ c₂ * N := mul_nonneg hc₂ hN
    rw [← ENNReal.ofReal_add hm hC₁N, ← ENNReal.ofReal_add (by positivity) hc₂N,
      ← ENNReal.ofReal_mul hCG, ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_add (by positivity) hC₁N, ← ENNReal.ofReal_add hm hN,
      ← ENNReal.ofReal_mul hpos.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 0 ≤ r * CG := mul_nonneg hr hCG
    have h2 : 0 ≤ r * CG * (C₁ + c₂) * M.toReal := by positivity
    have h3 : 0 ≤ (C₁ + 1) * M.toReal := by positivity
    have h4 : 0 ≤ r * CG * N := by positivity
    nlinarith [h1, h2, h3, h4]

/-- Restriction of the flat conormal identity on `B(0,s)` to a smaller concentric ball `B(0,ρ)`:
the volume integral over the upper half and the flux integral over the plane piece localise. -/
theorem gt836_v10b_restrict_identity {n : ℕ} (j : Fin n) {s ρ : ℝ} (hρs : ρ ≤ s)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (DU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (qh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hid : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s →
      (∫ y, (∑ i, ∑ k, A i k y * DU y k * (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | 0 < y j}) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0})
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    (∫ y, (∑ i, ∑ k, A i k y * DU y k * (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 < y j}) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ | y j = 0} := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
  have hball := Metric.ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin n))) hρs
  have h := hid ψ hψ hc (hs.trans hball)
  have hL : (∫ y, (∑ i, ∑ k, A i k y * DU y k * (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | 0 < y j}) =
      ∫ y, (∑ i, ∑ k, A i k y * DU y k * (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 < y j} := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt continuous_const hcont).measurableSet)
      (fun y hy => ⟨hball hy.1, hy.2⟩) ?_
    rintro y ⟨hy1, hy2⟩
    have hyρ : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun h' => hy2 ⟨h', hy1.2⟩
    have hy : y ∉ tsupport ψ := fun h' => hyρ (hs h')
    simp [fderiv_of_notMem_tsupport ℝ hy]
  have hR : (∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0}) =
      ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ | y j = 0} := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (Metric.isOpen_ball.measurableSet.inter
        (isClosed_eq hcont continuous_const).measurableSet)
      (fun y hy => ⟨hball hy.1, hy.2⟩) ?_
    rintro y ⟨hy1, hy2⟩
    have hyρ : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun h' => hy2 ⟨h', hy1.2⟩
    have hy : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hyρ (hs h'))
    simp [hy]
  rw [← hL, ← hR]
  exact h

end PaperFormalization.Internal

end
