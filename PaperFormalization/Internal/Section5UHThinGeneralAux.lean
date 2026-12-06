module

public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5UHThinSymmetricSphere
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHStatementsA5A1
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): auxiliary lemmas for the general thin plus-phase estimate

Averaged L² deviation from the mean versus from a constant; the outer pointed sphere norm of Proposition 5.1's
output; the decay arithmetic for the third clause of Proposition 5.1 (`ε/μ` versus `ε`); the doubled patches of the
small centres lie in `Ω_{3R/8}`; the second estimate of Theorem 3.1 turned into a pointwise gradient bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-! ### auxiliary lemmas -/

theorem section5_tg_avgL2_mean_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hf : MemLp f 2 (volume.restrict S)) :
    section3AverageL2 S (fun x => f x - section3Mean S f) ≤
      2 * section3AverageL2 S (fun x => f x - c) := by
  unfold section3AverageL2 section3Mean
  have : IsProbabilityMeasure ((volume S)⁻¹ • volume.restrict S) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS0 hS]
  have hfP : MemLp f 2 ((volume S)⁻¹ • volume.restrict S) :=
    hf.smul_measure (ENNReal.inv_ne_top.2 hS0)
  have havg : average (volume.restrict S) f = average ((volume S)⁻¹ • volume.restrict S) f := by
    rw [average_eq' (volume.restrict S), Measure.restrict_apply_univ, average_eq_integral]
  rw [havg]
  have h := section5_centered_eLpNorm_le ((volume S)⁻¹ • volume.restrict S) f (fun _ => c) hfP
    (memLp_const c)
  rw [average_const] at h
  calc _ ≤ _ := h
    _ = _ := by simp

theorem section5_tg_avgL2_mean_ae {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞) {f F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfF : f =ᵐ[volume.restrict S] F) (c m : ℝ) (hF : MemLp F 2 (volume.restrict S))
    (havg : section3AverageL2 S (fun x => F x - c) ≤ ENNReal.ofReal m) :
    section3AverageL2 S (fun x => f x - section3Mean S f) ≤ ENNReal.ofReal (2 * m) := by
  have hmean : section3Mean S f = section3Mean S F := by
    unfold section3Mean; exact average_congr hfF
  rw [hmean]
  have hc : section3AverageL2 S (fun x => f x - section3Mean S F) =
      section3AverageL2 S (fun x => F x - section3Mean S F) :=
    section5_ts_avgL2_congr rfl (hfF.mono fun x hx => by simp only [hx])
  rw [hc]
  refine (section5_tg_avgL2_mean_le S hS0 hS F c hF).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

theorem section5_tg_outer_le {d : ℕ} (hd : 1 ≤ d) {R₀ K c : ℝ} (hR₀ : 0 < R₀) (hc : |c| ≤ K)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hvc : ContinuousOn v (ball 0 R₀))
    (hvK : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |v t| ≤ K)
    (_hmem : MemLp v 2 (section5SphereProbability d hd R₀ hR₀))
    (hlim : Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R₀) (𝓝 0)) :
    eLpNorm (fun t => v t - c) 2 (section5SphereProbability d hd R₀ hR₀) ≤
      ENNReal.ofReal (2 * K) := by
  have := section5_sphere_isProbability d hd 1 zero_lt_one
  rw [section5_sphere_pointed_scale d hd R₀ hR₀]
  have hbound : ∀ r ∈ Set.Ioo 0 R₀,
      eLpNorm (fun θ => v (R₀ • θ) - c) 2 (section5SphereProbability d hd 1 zero_lt_one) ≤
        ENNReal.ofReal (2 * K) + eLpNorm (fun θ : EuclideanSpace ℝ (Fin d) =>
          v (r • θ) - v (R₀ • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) := by
    intro r hr
    have hr1 : MemLp (fun θ => v (r • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) :=
      section5_radial_memLp_slice d hd hr.1 hr.2 v hvc
    have hsplit : (fun θ : EuclideanSpace ℝ (Fin d) => v (R₀ • θ) - c) =
        (fun θ => v (r • θ) - c) - fun θ => v (r • θ) - v (R₀ • θ) := by
      funext θ; simp only [Pi.sub_apply]; ring
    rw [hsplit]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ le_rfl)
    refine section5_eLpNorm_sub_le_of_ae_bound _ (fun θ => v (r • θ)) (fun _ => c)
      hr1.aestronglyMeasurable aestronglyMeasurable_const (2 * K) ?_
    filter_upwards [section5_radial_sphere_ae_norm d hd 1 zero_lt_one] with t ht
    have hmem' : r • t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      rw [mem_ball_zero_iff, norm_smul, ht, Real.norm_eq_abs, abs_of_pos hr.1, mul_one]
      exact hr.2
    have h1 := hvK _ hmem'
    calc |v (r • t) - c| ≤ |v (r • t)| + |c| := abs_sub _ _
      _ ≤ 2 * K := by linarith
  have hT : Tendsto (fun r => ENNReal.ofReal (2 * K) + eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R₀)
      (𝓝 (ENNReal.ofReal (2 * K) + 0)) :=
    tendsto_const_nhds.add hlim
  rw [add_zero] at hT
  exact ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) hbound)

theorem section5_tg_decay_arith {CT CA Kk K ρ ε μ β : ℝ} {wF wG A₀ : ℝ≥0∞} (hCT : 0 ≤ CT)
    (hCA : 0 ≤ CA) (hKk : 0 ≤ Kk) (hK : 0 ≤ K) (hε : 0 < ε) (hμ : 0 < μ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hF : wF ≤ ENNReal.ofReal (CA * Kk)) (hG : wG ≤ ENNReal.ofReal (CA * Kk))
    (hA : A₀ ≤ ENNReal.ofReal (2 * K)) :
    ENNReal.ofReal CT * (wF + wG + A₀) * ENNReal.ofReal ((ε / μ + ρ ^ 2) ^ (β / 2)) ≤
      ENNReal.ofReal (CT * (2 * CA * Kk + 2 * K) * max 1 μ⁻¹ * (ε + ρ ^ 2) ^ (β / 2)) := by
  have hm1 : (1 : ℝ) ≤ max 1 μ⁻¹ := le_max_left _ _
  have hD : 0 ≤ ε + ρ ^ 2 := by positivity
  have hle : ε / μ + ρ ^ 2 ≤ max 1 μ⁻¹ * (ε + ρ ^ 2) := by
    have h1 : ε / μ ≤ max 1 μ⁻¹ * ε := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
    have h2 : ρ ^ 2 ≤ max 1 μ⁻¹ * ρ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hm1
    linarith [mul_add (max 1 μ⁻¹) ε (ρ ^ 2)]
  have hpow : (ε / μ + ρ ^ 2) ^ (β / 2) ≤ max 1 μ⁻¹ * (ε + ρ ^ 2) ^ (β / 2) := by
    calc (ε / μ + ρ ^ 2) ^ (β / 2) ≤ (max 1 μ⁻¹ * (ε + ρ ^ 2)) ^ (β / 2) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = (max 1 μ⁻¹) ^ (β / 2) * (ε + ρ ^ 2) ^ (β / 2) :=
          Real.mul_rpow (by positivity) hD
      _ ≤ max 1 μ⁻¹ * (ε + ρ ^ 2) ^ (β / 2) := by
          gcongr
          calc (max 1 μ⁻¹) ^ (β / 2) ≤ (max 1 μ⁻¹) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
            _ = max 1 μ⁻¹ := Real.rpow_one _
  calc ENNReal.ofReal CT * (wF + wG + A₀) * ENNReal.ofReal ((ε / μ + ρ ^ 2) ^ (β / 2))
      ≤ ENNReal.ofReal CT * (ENNReal.ofReal (CA * Kk) + ENNReal.ofReal (CA * Kk) +
          ENNReal.ofReal (2 * K)) * ENNReal.ofReal (max 1 μ⁻¹ * (ε + ρ ^ 2) ^ (β / 2)) := by
        gcongr
    _ = ENNReal.ofReal (CT * (2 * CA * Kk + 2 * K) * max 1 μ⁻¹ * (ε + ρ ^ 2) ^ (β / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem section5_tg_patch_sub {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R ^ 2 / 16) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16)) :
    section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
      section3GapSet Set.univ a Q ε R h 0 (3 * R / 8) := by
  have hξ : ‖(Q (x₀ - a)).fst‖ < R / 16 := by
    have := hx₀.2.2.2.2; rwa [sub_zero] at this
  have hξ0 := norm_nonneg (Q (x₀ - a)).fst
  have h2r : 2 * section3Scale ε (Q (x₀ - a)).fst ≤ R / 4 := by
    unfold section3Scale
    have hs : Real.sqrt (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ≤ R / 2 := by
      calc Real.sqrt (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ≤ Real.sqrt ((R / 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_self_lt_mul_self hξ0 hξ])
        _ = R / 2 := Real.sqrt_sq (by positivity)
    linarith
  intro x hx
  refine ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, ?_⟩
  rw [sub_zero]
  have h1 := hx.2.2.2.2
  have h2 := norm_sub_norm_le (Q (x - a)).fst (Q (x₀ - a)).fst
  linarith

theorem section5_tg_supNorm_le {n : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} (hf : ∀ x ∈ N, |f x| ≤ s) :
    section3SupNorm N f ≤ ENNReal.ofReal s := by
  unfold section3SupNorm
  exact iSup_le fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hf x x.2)

theorem section5_tg_grad_of_s3 {n : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {r C₂ m Kg rθ s : ℝ} {avg J G H S : ℝ≥0∞} (hr : 0 < r)
    (hC₂ : 0 ≤ C₂) (hm : 0 ≤ m) (hKg : 0 ≤ Kg) (hrθ : 0 ≤ rθ) (hs : 0 ≤ s)
    (hL : ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) + H ≤
      ENNReal.ofReal C₂ * (avg + J + ENNReal.ofReal rθ * G + ENNReal.ofReal r * S))
    (havg : avg ≤ ENNReal.ofReal m) (hJ : J = 0) (hG : G ≤ ENNReal.ofReal Kg)
    (hS : S ≤ ENNReal.ofReal s) :
    ∀ y ∈ N, ‖fderiv ℝ V y‖ ≤ C₂ * (m + rθ * Kg + r * s) / r := by
  intro y hy
  have h1 : ENNReal.ofReal ‖fderiv ℝ V y‖ ≤ section3SupNorm N (fderiv ℝ V) :=
    le_iSup (fun x : N => ENNReal.ofReal ‖fderiv ℝ V x‖) ⟨y, hy⟩
  have h2 : ENNReal.ofReal (r * ‖fderiv ℝ V y‖) ≤
      ENNReal.ofReal (C₂ * (m + rθ * Kg + r * s)) := by
    rw [ENNReal.ofReal_mul hr.le]
    calc ENNReal.ofReal r * ENNReal.ofReal ‖fderiv ℝ V y‖
        ≤ ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) := by gcongr
      _ ≤ ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) + H := le_self_add
      _ ≤ _ := hL
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal m + 0 + ENNReal.ofReal rθ * ENNReal.ofReal Kg +
            ENNReal.ofReal r * ENNReal.ofReal s) := by
          rw [hJ]; gcongr
      _ = ENNReal.ofReal (C₂ * (m + rθ * Kg + r * s)) := by
          rw [add_zero, ← ENNReal.ofReal_mul hrθ, ← ENNReal.ofReal_mul hr.le,
            ← ENNReal.ofReal_add hm (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₂]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [le_div_iff₀ hr]
  calc ‖fderiv ℝ V y‖ * r = r * ‖fderiv ℝ V y‖ := mul_comm _ _
    _ ≤ _ := h2

theorem section5_tg_near_arith {C₂ CA2 Q₀ K R r β θ : ℝ} (hC₂ : 0 ≤ C₂) (hCA2 : 0 ≤ CA2)
    (_hQ₀ : 0 ≤ Q₀) (hK : 0 ≤ K) (hr : 0 < r) (hrR : r ≤ R) (hβθ : β ≤ θ) (hθ1 : θ ≤ 1)
    (hβ0 : 0 ≤ β) :
    C₂ * (2 * (Q₀ * K * r ^ β) + r ^ θ * (2 * K) + r * (CA2 * K)) / r ≤
      C₂ * (2 * Q₀ + 2 * max 1 R + CA2 * max 1 R) * K * r ^ (β - 1) := by
  have h1 := section5_ts_rpow_shift hr hrR hβθ (by linarith)
  have h2 := section5_ts_rpow_shift hr hrR (by linarith : β ≤ 1) (by linarith)
  rw [Real.rpow_one] at h2
  have e : r ^ (β - 1) = r ^ β / r := Real.rpow_sub_one hr.ne' β
  rw [e]
  calc C₂ * (2 * (Q₀ * K * r ^ β) + r ^ θ * (2 * K) + r * (CA2 * K)) / r
      ≤ C₂ * (2 * (Q₀ * K * r ^ β) + max 1 R * r ^ β * (2 * K) +
          max 1 R * r ^ β * (CA2 * K)) / r := by gcongr
    _ = C₂ * (2 * Q₀ + 2 * max 1 R + CA2 * max 1 R) * K * (r ^ β / r) := by ring

theorem section5_tg_amp_arith {CB Q₀ Λ K r β : ℝ} (hr : 0 < r) :
    CB * (Q₀ * K * r ^ β + r * (Λ * K * r ^ (β - 1))) = CB * (Q₀ + Λ) * K * r ^ β := by
  have e : r ^ (β - 1) = r ^ β / r := Real.rpow_sub_one hr.ne' β
  have hr' : r * (r ^ β / r) = r ^ β := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']
  rw [e]
  calc CB * (Q₀ * K * r ^ β + r * (Λ * K * (r ^ β / r)))
      = CB * (Q₀ * K * r ^ β + Λ * K * (r * (r ^ β / r))) := by ring
    _ = CB * (Q₀ + Λ) * K * r ^ β := by rw [hr']; ring

end PaperFormalization.Internal
