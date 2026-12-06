module

public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.GTC1AlphaNorm
public import PaperFormalization.Internal.Section2NormComparisonAux
import Mathlib.Tactic.NormNum

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2 PaperFormalization.Holder

@[expose] noncomputable def section2_gt_coordinate_value {n : ℕ}
    (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fderiv ℝ f x) (PiLp.single 2 i (1 : ℝ))

theorem section2_gt_coordinate_eq_gradient {n : ℕ} (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    section2_gt_coordinate_value i f x = gradient f x i := by
  dsimp [section2_gt_coordinate_value]
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [show (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.basisFun (Fin n) ℝ i by simp [EuclideanSpace.basisFun_apply]]
  exact EuclideanSpace.inner_basisFun_real (Fin n) (gradient f x) i

theorem section2_gt_norm_comparison : ∀
    (n : ℕ), 0 < n → ∀ (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (v : {f : EuclideanSpace ℝ (Fin n) → ℝ //
      ∀ x ∈ S, DifferentiableAt ℝ f x}),
  Holder.gt_c1_alpha_norm S β v ≤ PaperFormalization.Section2.section2C1BetaNorm β S v ∧
  PaperFormalization.Section2.section2C1BetaNorm β S v ≤
    ENNReal.ofReal (Real.sqrt n) * Holder.gt_c1_alpha_norm S β v := by
  intro n hn β S v
  let f : EuclideanSpace ℝ (Fin n) → ℝ := v.1
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x => fderiv ℝ f x
  let val : ℝ≥0∞ := ⨆ x : S, ENNReal.ofReal |f x|
  let der : ℝ≥0∞ := ⨆ i : Fin n, ⨆ x : S, ENNReal.ofReal |section2_gt_coordinate_value i f x|
  let sem : ℝ≥0∞ := ⨆ i : Fin n, eHolderNorm β (fun x : S => section2_gt_coordinate_value i f x)
  let fullVal : ℝ≥0∞ := Section3.section3SupNorm S f
  let fullDer : ℝ≥0∞ := Section3.section3SupNorm S (d)
  let fullSem : ℝ≥0∞ := Section3.section3HolderSeminorm β S d
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt n)
  have hval : fullVal = val := by simp [fullVal, val, Section3.section3SupNorm, f, Real.norm_eq_abs]
  have hgt : Holder.gt_c1_alpha_norm S β v = val + der + sem := by
    rfl
  have hfull : section2C1BetaNorm β S v = fullVal + fullDer + fullSem := by
    rfl
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
    calc
      1 = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn1
  have hK1 : 1 ≤ K := by
    simpa [K] using (ENNReal.ofReal_le_ofReal hsqrt1)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK1
  have hderlow : der ≤ fullDer := by
    dsimp [der, fullDer, Section3.section3SupNorm]
    apply iSup_le
    intro i
    apply iSup_le
    intro x
    have hpoint : |section2_gt_coordinate_value i f x| ≤ ‖d x‖ := by
      let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
      calc
        |section2_gt_coordinate_value i f x| = ‖d x e‖ := by simp [section2_gt_coordinate_value, d, e]
        _ ≤ ‖d x‖ * ‖e‖ := (d x).le_opNorm e
        _ = ‖d x‖ := by
          rw [show e = EuclideanSpace.basisFun (Fin n) ℝ i by simp [e]]
          simp [EuclideanSpace.basisFun]
    exact (ENNReal.ofReal_le_ofReal hpoint).trans (le_iSup (fun y : S =>
      ENNReal.ofReal ‖d y‖) x)
  have hsemiLow_i (i : Fin n) :
      eHolderNorm β (fun x : S => section2_gt_coordinate_value i f x) ≤
        eHolderNorm β (fun x : S => d x) := by
    unfold eHolderNorm
    apply le_iInf
    intro C
    apply le_iInf
    intro hC
    have hcoord : HolderWith C β (fun x : S => section2_gt_coordinate_value i f x) := by
      intro x y
      simpa [section2_gt_coordinate_value, d, f] using
        (section2_gt_eval_edist_le (d x.1) (d y.1) i).trans (hC x y)
    exact iInf₂_le C hcoord
  have hsemlow : sem ≤ fullSem := by
    dsimp [sem, fullSem, Section3.section3HolderSeminorm]
    exact iSup_le hsemiLow_i
  have hlow : Holder.gt_c1_alpha_norm S β v ≤ section2C1BetaNorm β S v := by
    rw [hgt, hfull, hval]
    exact add_le_add (add_le_add le_rfl hderlow) hsemlow
  have hderup : fullDer ≤ K * der := by
    by_cases htop : der = ∞
    · rw [htop, ENNReal.mul_top (ne_of_gt hKpos)]
      exact le_top
    · have hcoord (i : Fin n) (x : S) : |section2_gt_coordinate_value i f x| ≤ der.toReal := by
        have hle : ENNReal.ofReal |section2_gt_coordinate_value i f x| ≤ der := by
          dsimp [der]
          exact le_iSup_of_le i (le_iSup_of_le x le_rfl)
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
      have hcoordSup (x : S) : (⨆ i : Fin n, |gradient f x i|) ≤ der.toReal := by
        apply section2_gt_iSup_le_of_all hn
        intro i
        rw [← section2_gt_coordinate_eq_gradient i f x.1]
        exact hcoord i x
      have hpoint (x : S) : ‖d x‖ ≤ Real.sqrt n * der.toReal := by
        calc
          ‖d x‖ = ‖gradient f x‖ := fderiv_norm_eq_gradient_norm f x
          _ ≤ Real.sqrt n * ⨆ i : Fin n, |gradient f x i| := section2_gt_norm_le_sqrt_sup _
          _ ≤ Real.sqrt n * der.toReal :=
            mul_le_mul_of_nonneg_left (hcoordSup x) (Real.sqrt_nonneg _)
      have hpointENN (x : S) : ENNReal.ofReal ‖d x‖ ≤ K * der := by
        calc
          ENNReal.ofReal ‖d x‖ ≤ ENNReal.ofReal (Real.sqrt n * der.toReal) :=
            ENNReal.ofReal_le_ofReal (hpoint x)
          _ = K * der := by
            rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal htop]
      dsimp [fullDer, Section3.section3SupNorm]
      exact iSup_le hpointENN
  have hsemup : fullSem ≤ K * sem := by
    by_cases htop : sem = ∞
    · rw [htop, ENNReal.mul_top (ne_of_gt hKpos)]
      exact le_top
    · let C : ℝ≥0 := sem.toNNReal
      have hCcoe : (C : ℝ≥0∞) = sem := ENNReal.coe_toNNReal htop
      have hcoordSemi (i : Fin n) :
          eHolderNorm β (fun x : S => section2_gt_coordinate_value i f x) ≤ sem := by
        dsimp [sem]
        exact le_iSup (fun j : Fin n => eHolderNorm β (fun x : S => section2_gt_coordinate_value j f x)) i
      have hcoordHolder (i : Fin n) :
          HolderWith C β (fun x : S => section2_gt_coordinate_value i f x) := by
        have hfinite : eHolderNorm β (fun x : S => section2_gt_coordinate_value i f x) < ∞ :=
          lt_of_le_of_lt (hcoordSemi i) (lt_top_iff_ne_top.mpr htop)
        have hmem : MemHolder β (fun x : S => section2_gt_coordinate_value i f x) := eHolderNorm_lt_top.mp hfinite
        have hconst : nnHolderNorm β (fun x : S => section2_gt_coordinate_value i f x) ≤ C := by
          apply ENNReal.coe_le_coe.mp
          rw [hmem.coe_nnHolderNorm_eq_eHolderNorm, hCcoe]
          exact hcoordSemi i
        exact hmem.holderWith.mono hconst
      have hcoordReal (i : Fin n) (x y : S) :
          |section2_gt_coordinate_value i f x - section2_gt_coordinate_value i f y| ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
        simpa [dist_eq_norm, Subtype.dist_eq] using (hcoordHolder i).dist_le x y
      have hgradDiff (x y : S) :
          ‖gradient f x - gradient f y‖ ≤
            Real.sqrt n * ((C : ℝ) * dist x y ^ (β : ℝ)) := by
        calc
          ‖gradient f x - gradient f y‖ ≤
              Real.sqrt n * ⨆ i : Fin n, |(gradient f x - gradient f y) i| :=
            section2_gt_norm_le_sqrt_sup _
          _ ≤ Real.sqrt n * ((C : ℝ) * dist x y ^ (β : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            apply section2_gt_iSup_le_of_all hn
            intro i
            change |gradient f x.1 i - gradient f y.1 i| ≤ _
            rw [← section2_gt_coordinate_eq_gradient i f x.1, ← section2_gt_coordinate_eq_gradient i f y.1]
            exact hcoordReal i x y
      have hderDiff (x y : S) :
          ‖d x - d y‖ ≤ Real.sqrt n * ((C : ℝ) * dist x y ^ (β : ℝ)) := by
        calc
          ‖d x - d y‖ = ‖gradient f x - gradient f y‖ := by
            simpa [d] using section2_gt_fderiv_sub_norm f x.1 y.1
          _ ≤ Real.sqrt n * ((C : ℝ) * dist x y ^ (β : ℝ)) := hgradDiff x y
      let Cfull : ℝ≥0 := ⟨Real.sqrt n * (C : ℝ), mul_nonneg (Real.sqrt_nonneg _) C.2⟩
      have hCfullcoe : (Cfull : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt n * (C : ℝ)) := by
        calc
          (Cfull : ℝ≥0∞) =
              (NNReal.mk (Real.sqrt n * (C : ℝ))
                (mul_nonneg (Real.sqrt_nonneg _) C.2) : ℝ≥0∞) := by
            exact congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) (Subtype.ext rfl)
          _ = ENNReal.ofReal (Real.sqrt n * (C : ℝ)) :=
            (ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (Real.sqrt_nonneg _) C.2)).symm
      have hHolder : HolderWith Cfull β (fun x : S => d x) := by
        intro x y
        simp only [edist_dist, dist_eq_norm, Subtype.dist_eq, hCfullcoe]
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by exact_mod_cast β.2)]
        calc
          ENNReal.ofReal ‖d x.1 - d y.1‖ ≤
              ENNReal.ofReal ((Real.sqrt n * (C : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ (β : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by
              simpa [dist_eq_norm, Subtype.dist_eq, mul_assoc] using hderDiff x y)
          _ = ENNReal.ofReal (Real.sqrt n * (C : ℝ)) *
                ENNReal.ofReal (‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ^ (β : ℝ)) :=
            ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) C.2)
      have hCfull : (Cfull : ℝ≥0∞) = K * sem := by
        calc
          (Cfull : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt n * (C : ℝ)) := hCfullcoe
          _ = ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (C : ℝ) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)
          _ = K * sem := by
            calc
              _ = ENNReal.ofReal (Real.sqrt n) * (C : ℝ≥0∞) :=
                congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.sqrt n) * z)
                  (ENNReal.ofReal_eq_coe_nnreal C.2)
              _ = K * sem := by dsimp [K]; rw [hCcoe]
      have hfullSemi : fullSem ≤ (Cfull : ℝ≥0∞) := by
        simpa [fullSem, Section3.section3HolderSeminorm] using hHolder.eHolderNorm_le
      calc
        fullSem ≤ (Cfull : ℝ≥0∞) := hfullSemi
        _ = K * sem := hCfull
  have hvalup : val ≤ K * val := by
    calc
      val = 1 * val := by simp
      _ ≤ K * val := mul_le_mul_of_nonneg_right hK1 bot_le
  have hup : section2C1BetaNorm β S v ≤ ENNReal.ofReal (Real.sqrt n) *
      Holder.gt_c1_alpha_norm S β v := by
    rw [hfull, hgt, hval]
    calc
      fullVal + fullDer + fullSem ≤ K * val + K * der + K * sem :=
        add_le_add (add_le_add hvalup hderup) hsemup
      _ = K * (val + der + sem) := by simp [mul_add, add_assoc]
      _ = ENNReal.ofReal (Real.sqrt n) * (val + der + sem) := rfl
  exact ⟨hlow, hup⟩

end PaperFormalization.Internal

end
