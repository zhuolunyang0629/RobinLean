module

public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import PaperFormalization.Frozen.DongLiBoundaryDatum
public import PaperFormalization.Frozen.DongLiDualNorm
public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.MeasureTheory.Function.Holder

/-! Internal consequences of the literal Dong–Li definitions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- The Dong–Li chart definition implies the project local Lipschitz graph boundary. -/
theorem dongli_lipschitz_domain_to_has_lipschitz_boundary
    {d : ℕ} (M R₀ : ℝ) (Ω : dongli_O d)
    (hΩ : dongli_lipschitz_domain d M R₀ Ω) :
    PaperFormalization.Geometry.has_lipschitz_boundary Ω := by
  rcases hΩ with ⟨hM, hR₀, hchart⟩
  intro x hx
  obtain ⟨Q, ψ, hψ, hchartx⟩ := hchart x hx
  let r : ℝ := R₀ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hlocal : ∀ (y : dongli_E (d - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (Ω : Set (dongli_E d)) ↔ ψ y < t) := by
    intro y t hy ht
    let z : dongli_E d := x + Q.symm (WithLp.toLp 2 (y, t))
    have hdist : dist z x < R₀ := by
      have hbound := PaperFormalization.Internal.phase_cylinder_dist x Q y t
      dsimp [z, r] at *
      linarith
    have hcoord : Q (z - x) = WithLp.toLp 2 (y, t) := by
      dsimp [z]
      rw [show x + Q.symm (WithLp.toLp 2 (y, t)) - x =
        Q.symm (WithLp.toLp 2 (y, t)) by abel, Q.apply_symm_apply]
    have hz := hchartx z (Metric.mem_ball.mpr hdist)
    simpa only [hcoord, WithLp.toLp_fst, WithLp.toLp_snd] using hz
  have hψ0 : ψ 0 = 0 := by
    have hxcoord : x + Q.symm (WithLp.toLp 2
        ((0 : dongli_E (d - 1)), (0 : ℝ))) = x := by simp
    have hx' : x + Q.symm (WithLp.toLp 2
        ((0 : dongli_E (d - 1)), (0 : ℝ))) ∈ frontier (Ω : Set (dongli_E d)) := by
      simpa only [hxcoord] using hx
    exact (PaperFormalization.Internal.mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph
      x Q hψ.continuous.continuousOn hlocal
      (by simpa [r] using hr) (by simpa [r] using hr)).mp hx'
  exact ⟨r, hr, Q, ψ, hψ0, Real.toNNReal M, hψ.lipschitzOnWith, hlocal⟩

/-- Boundedness and connectedness pass back through a realized rigid placement. -/
theorem dongli_realized_shapes :
    ∀ (d : ℕ) (B D : Fin 2 → dongli_O d) (Ω : dongli_O d)
      (R : Fin 2 → dongli_E d ≃ₗᵢ[ℝ] dongli_E d) (a : Fin 2 → dongli_E d),
      Bornology.IsBounded (Ω : Set (dongli_E d)) →
      (∀ i, IsConnected (D i : Set (dongli_E d))) →
      (∀ i, (D i : Set (dongli_E d)) ⊆ Ω) →
      (∀ i, (D i : Set (dongli_E d)) =
        (fun x => R i x + a i) '' (B i : Set (dongli_E d))) →
      ∀ i, Bornology.IsBounded (B i : Set (dongli_E d)) ∧
        IsConnected (B i : Set (dongli_E d)) := by
  intro d B D Ω R a hΩ hD hsub hshape i
  let forward : dongli_E d → dongli_E d := fun x => R i x + a i
  let backward : dongli_E d → dongli_E d := fun y => (R i).symm (y - a i)
  have hleft : ∀ x, backward (forward x) = x := by
    intro x
    simp [forward, backward]
  have hB : (B i : Set (dongli_E d)) = backward '' (D i : Set (dongli_E d)) := by
    rw [hshape i]
    ext x
    constructor
    · intro hx
      exact ⟨forward x, ⟨x, hx, rfl⟩, hleft x⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, hzy⟩
      have hzx : z = x := by simpa [forward, backward] using hzy
      simpa [hzx] using hz
  have hDb : Bornology.IsBounded (D i : Set (dongli_E d)) := hΩ.subset (hsub i)
  have hLip : LipschitzWith 1 backward := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    dsimp only [backward]
    simp only [NNReal.coe_one, one_mul]
    rw [dist_eq_norm, dist_eq_norm]
    have hmap : (R i).symm (x - a i) - (R i).symm (y - a i) =
        (R i).symm (x - y) := by rw [← map_sub]; abel
    rw [hmap, (R i).symm.norm_map]
  constructor
  · rw [hB]
    exact hLip.isBounded_image hDb
  · rw [hB]
    exact (hD i).image backward hLip.continuous.continuousOn

/-- Lp boundary flux defines a bounded element of the selected dual. -/
theorem dongli_lp_to_dual :
    ∀ (d : ℕ), 2 ≤ d → ∀ (p M R₀ : ℝ), 1 < p → ∀ Ω : dongli_O d,
      Bornology.IsBounded (Ω : Set (dongli_E d)) → dongli_lipschitz_domain d M R₀ Ω →
      ∀ q : dongli_E d → ℝ, MemLp q (ENNReal.ofReal p) (dongli_surface d Ω) →
      ∃ ℓ : dongli_boundary_datum d p Ω,
        (∀ ψ : dongli_smooth_tests d,
          ℓ.val ψ = ∫ x, q x * (ψ : dongli_E d → ℝ) x ∂dongli_surface d Ω) ∧
        dongli_dual_norm d p Ω ℓ ≤
          eLpNorm q (ENNReal.ofReal p) (dongli_surface d Ω) := by
  intro d hd p M R₀ hp Ω hΩ hLip q hq
  let pStar : ℝ := p / (p - 1)
  let μ : Measure (dongli_E d) := dongli_surface d Ω
  have hpq : Real.HolderConjugate p pStar := by
    dsimp [pStar]
    exact Real.HolderConjugate.conjExponent hp
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal pStar) :=
    hpq.ennrealOfReal
  have hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω :=
    dongli_lipschitz_domain_to_has_lipschitz_boundary M R₀ Ω hLip
  have hsurface :
      (Measure.euclideanHausdorffMeasure (d - 1) : Measure (dongli_E d))
        (frontier (Ω : Set (dongli_E d))) < ⊤ :=
    euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hΩ hboundary
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure
      ((Measure.euclideanHausdorffMeasure (d - 1) : Measure (dongli_E d)).restrict
        (frontier (Ω : Set (dongli_E d))))
    exact isFiniteMeasure_restrict.mpr hsurface.ne
  have hmem : ∀ ψ : dongli_smooth_tests d,
      MemLp (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ := by
    intro ψ
    have hψcarrier :
        (ψ : dongli_E d → ℝ) ∈ (dongli_smooth_tests d).carrier :=
      (Submodule.mem_carrier (dongli_smooth_tests d)).mpr ψ.property
    have hψsmooth : ContDiff ℝ ∞ (ψ : dongli_E d → ℝ) := by
      simpa only [dongli_smooth_tests, Set.mem_ofPred_eq] using hψcarrier
    simpa only [μ, dongli_surface] using
      memLp_frontier_of_continuousOn hΩ hboundary
        hψsmooth.continuous.continuousOn (ENNReal.ofReal pStar)
  let pairing : dongli_smooth_tests d →ₗ[ℝ] ℝ := {
    toFun := fun ψ => ∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ
    map_add' := by
      intro ψ χ
      have hψ : Integrable (fun x => q x * (ψ : dongli_E d → ℝ) x) μ :=
        memLp_one_iff_integrable.mp (hq.mul (hmem ψ))
      have hχ : Integrable (fun x => q x * (χ : dongli_E d → ℝ) x) μ :=
        memLp_one_iff_integrable.mp (hq.mul (hmem χ))
      simpa only [Submodule.coe_add, Pi.add_apply, mul_add] using integral_add hψ hχ
    map_smul' := by
      intro c ψ
      calc
        ∫ x, q x * (c • (ψ : dongli_E d → ℝ)) x ∂μ =
            ∫ x, c • (q x * (ψ : dongli_E d → ℝ) x) ∂μ := by
              congr 1
              funext x
              simp [smul_eq_mul, mul_left_comm]
        _ = c • ∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ := integral_smul c _
  }
  have hpair_bound (ψ : dongli_smooth_tests d) :
      ENNReal.ofReal |∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ| ≤
        eLpNorm q (ENNReal.ofReal p) μ *
          eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ := by
    have hprod : MemLp (fun x => q x * (ψ : dongli_E d → ℝ) x) 1 μ :=
      hq.mul (hmem ψ)
    have hnorm : ‖∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ‖ₑ ≤
        eLpNorm (fun x => q x * (ψ : dongli_E d → ℝ) x) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hprod.aestronglyMeasurable]
      exact enorm_integral_le_lintegral_enorm _
    have hholder : eLpNorm (fun x => q x * (ψ : dongli_E d → ℝ) x) 1 μ ≤
        eLpNorm q (ENNReal.ofReal p) μ *
          eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ := by
      calc
        eLpNorm (fun x => q x * (ψ : dongli_E d → ℝ) x) 1 μ ≤
            1 * eLpNorm q (ENNReal.ofReal p) μ *
              eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ :=
          eLpNorm_le_eLpNorm_mul_eLpNorm (· * ·) 1 continuous_mul
            hq.aestronglyMeasurable (hmem ψ).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by simp)
        _ = _ := by simp
    calc
      ENNReal.ofReal |∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ| =
          ‖∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ‖ₑ :=
            (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ eLpNorm (fun x => q x * (ψ : dongli_E d → ℝ) x) 1 μ := hnorm
      _ ≤ eLpNorm q (ENNReal.ofReal p) μ *
            eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ := hholder
  have hψnorm : ∀ ψ : dongli_smooth_tests d,
      eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ ≤
        dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) := by
    intro ψ
    unfold dongli_boundary_norm
    change eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ ≤
      eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ + _
    exact le_add_of_nonneg_right (by positivity)
  have hlocal : ∀ ψ χ : dongli_smooth_tests d,
      Set.EqOn (ψ : dongli_E d → ℝ) (χ : dongli_E d → ℝ)
        (frontier (Ω : Set (dongli_E d))) → pairing ψ = pairing χ := by
    intro ψ χ heq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    rw [heq hx]
  have hqtop : eLpNorm q (ENNReal.ofReal p) μ ≠ ⊤ := hq.eLpNorm_ne_top
  have hC : ((eLpNorm q (ENNReal.ofReal p) μ).toNNReal : ℝ≥0∞) =
      eLpNorm q (ENNReal.ofReal p) μ := ENNReal.coe_toNNReal hqtop
  have hcarrier : ∀ ψ : dongli_smooth_tests d,
      ENNReal.ofReal |pairing ψ| ≤
        ((eLpNorm q (ENNReal.ofReal p) μ).toNNReal : ℝ≥0∞) *
          dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) := by
    intro ψ
    calc
      ENNReal.ofReal |pairing ψ| ≤
          eLpNorm q (ENNReal.ofReal p) μ *
            eLpNorm (ψ : dongli_E d → ℝ) (ENNReal.ofReal pStar) μ := by
              change ENNReal.ofReal |∫ x, q x * (ψ : dongli_E d → ℝ) x ∂μ| ≤ _
              exact hpair_bound ψ
      _ ≤ eLpNorm q (ENNReal.ofReal p) μ *
            dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) := by
              gcongr
              exact hψnorm ψ
      _ = _ := by rw [hC]
  have hdual : dongli_dual_norm d p Ω
      ⟨pairing, hlocal, ⟨(eLpNorm q (ENNReal.ofReal p) μ).toNNReal, hcarrier⟩⟩ ≤
        eLpNorm q (ENNReal.ofReal p) μ := by
    unfold dongli_dual_norm
    apply iSup_le
    intro ψ
    apply ENNReal.div_le_of_le_mul'
    calc
      ENNReal.ofReal |pairing ψ| ≤
          eLpNorm q (ENNReal.ofReal p) μ *
            dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) := by
              calc
                ENNReal.ofReal |pairing ψ| ≤
                    ((eLpNorm q (ENNReal.ofReal p) μ).toNNReal : ℝ≥0∞) *
                      dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) := hcarrier ψ
                _ = _ := by rw [hC]
      _ = dongli_boundary_norm d p Ω (ψ : dongli_E d → ℝ) *
            eLpNorm q (ENNReal.ofReal p) μ := mul_comm _ _
  refine ⟨⟨pairing, hlocal, ⟨(eLpNorm q (ENNReal.ofReal p) μ).toNNReal, hcarrier⟩⟩,
    ?_, hdual⟩
  intro ψ
  rfl

end PaperFormalization.Internal

end
