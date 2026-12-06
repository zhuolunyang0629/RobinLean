module

public import PaperFormalization.Internal.Section7LinearZeroExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 7, Lemma 7.3: pointwise and element-level helpers

`H¹` elements from `L²` pairs with a weak gradient, the half cut `1_{x_j > 0} w` of an odd element,
the pairing `⟪∇w, ∇ψ⟫ = |∇ψ|²` and the jump inequality for `ψ = (1_{x_j > 0} w)⁺`, and oddness of differences. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- An `H¹(W)` element from an `L²` pair with a weak gradient. -/
theorem section7_linear_h1_of_weak {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hG : MemLp G 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (h : has_weak_gradient_on W f G) :
    ∃ z : ↥(h1_subspace W),
      (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))] f ∧
      (z.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))] G :=
  ⟨⟨WithLp.toLp 2 (hf.toLp f, hG.toLp G),
    (has_weak_gradient_on_congr_ae hf.coeFn_toLp.symm hG.coeFn_toLp.symm).mp h⟩,
    hf.coeFn_toLp, hG.coeFn_toLp⟩

/-- The open half space `{x_j > 0}` is measurable. -/
theorem section7_linear_half_measurable {n : ℕ} (j : Fin n) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x j} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurableSet

/-- The half cut `1_{x_j > 0} w` of an odd `H¹(W)` element is again in `H¹(W)`. -/
theorem section7_linear_half_element {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) (w : ↥(h1_subspace W))
    (hodd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x) = -w.val.fst x) :
    ∃ z : ↥(h1_subspace W),
      (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))]
        {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator (w.val.fst : EuclideanSpace ℝ (Fin n) →
            ℝ) ∧
      (z.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))]
        {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator
          (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  section7_linear_h1_of_weak ((Lp.memLp _).indicator (section7_linear_half_measurable
      j).nullMeasurableSet)
    ((Lp.memLp _).indicator (section7_linear_half_measurable j).nullMeasurableSet)
    (section7_linear_zero_extension n j W hWR _ _ w.property hodd)

/-- `⟪∇w, ∇ψ⟫ = |∇ψ|²` for `ψ = (1_S w)⁺`. -/
theorem section7_linear_pair_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} (S : Set α) {f zf : α → ℝ} {G Gz Gψ : α → E}
    (hzf : zf =ᵐ[μ] S.indicator f) (hGz : Gz =ᵐ[μ] S.indicator G)
    (hGψ : Gψ =ᵐ[μ] fun x => if 0 < zf x then Gz x else 0) :
    ∀ᵐ x ∂μ, inner ℝ (G x) (Gψ x) = ‖Gψ x‖ ^ 2 := by
  filter_upwards [hzf, hGz, hGψ] with x h1 h2 h3
  rw [h3]
  by_cases hpos : 0 < zf x
  · have hxS : x ∈ S := by
      by_contra hxS
      rw [h1, indicator_of_notMem hxS] at hpos
      exact lt_irrefl _ hpos
    rw [if_pos hpos, h2, indicator_of_mem hxS, real_inner_self_eq_norm_sq]
  · rw [if_neg hpos, inner_zero_right, norm_zero]
    ring

/-- `(a⁺ - b⁺)² ≤ (a - b)(a⁺ - b⁺)`. -/
theorem section7_linear_posjump (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 ≤ (a - b) * (max a 0 - max b 0) := by
  have ea := min_add_max a 0
  have eb := min_add_max b 0
  have key : (a - b) * (max a 0 - max b 0) - (max a 0 - max b 0) ^ 2 =
      (max a 0 - max b 0) * (min a 0 - min b 0) := by
    have hab : a - b = (max a 0 - max b 0) + (min a 0 - min b 0) := by linarith
    rw [hab]
    ring
  have hnn : 0 ≤ (max a 0 - max b 0) * (min a 0 - min b 0) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (max_le_max h le_rfl))
        (sub_nonpos.2 (min_le_min h le_rfl))
    · exact mul_nonneg (sub_nonneg.2 (max_le_max h le_rfl)) (sub_nonneg.2 (min_le_min h le_rfl))
  linarith

/-- The jump inequality for the traces of `ψ = (1_S w)⁺` on both sides. -/
theorem section7_linear_jump_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} (S : Set α)
    {a b a' b' : α → ℝ} (ha' : a' =ᵐ[ν] fun x => max (S.indicator a x - 0) 0)
    (hb' : b' =ᵐ[ν] fun x => max (S.indicator b x - 0) 0) :
    ∀ᵐ x ∂ν, (a' x - b' x) ^ 2 ≤ (a x - b x) * (a' x - b' x) := by
  filter_upwards [ha', hb'] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, sub_zero]
    exact section7_linear_posjump _ _
  · simp only [indicator_of_notMem hx, sub_zero, max_self, sub_self, mul_zero]
    norm_num

/-- `x_j ψ ≥ 0` for `ψ = (1_{x_j > 0} a)⁺`. -/
theorem section7_linear_coord_nonneg_ae {n : ℕ} (j : Fin n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {t a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ht : t =ᵐ[ν] fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator a x - 0) 0) :
    ∀ᵐ x ∂ν, 0 ≤ x j * t x := by
  filter_upwards [ht] with x h
  rw [h]
  by_cases hx : 0 < x j
  · exact mul_nonneg hx.le (le_max_right _ _)
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin n) | 0 < x j} from hx)]
    simp

/-- Oddness of `F - b` for a.e. odd `F` and `b`. -/
theorem section7_linear_odd_sub {n : ℕ} (j : Fin n) {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : MeasurableSet W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ W ↔ x ∈ W) {f F b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f =ᵐ[volume.restrict W] fun x => F x - b x)
    (hF : ∀ᵐ x ∂volume.restrict W, F (gt836ReflectionIsometry j x) = -F x)
    (hb : ∀ᵐ x ∂volume.restrict W, b (gt836ReflectionIsometry j x) = -b x) :
    ∀ᵐ x ∂volume.restrict W, f (gt836ReflectionIsometry j x) = -f x := by
  have hR := section7_linear_refl_measurePreserving j hW hWR
  have h1 := hR.quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [h1, hf, hb, hF] with x e1 e2 e3 e4
  simp only [Function.comp_apply] at e1
  rw [e1, e2, e3, e4]
  ring

/-- Oddness transfers along a.e. equality with a function that is odd on `W`. -/
theorem section7_linear_odd_of_eq {n : ℕ} (j : Fin n) {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : MeasurableSet W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ W ↔ x ∈ W) {f F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f =ᵐ[volume.restrict W] F) (hF : ∀ x ∈ W, F (gt836ReflectionIsometry j x) = -F x) :
    ∀ᵐ x ∂volume.restrict W, f (gt836ReflectionIsometry j x) = -f x := by
  have hR := section7_linear_refl_measurePreserving j hW hWR
  have h1 := hR.quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [h1, hf, ae_restrict_mem hW] with x e1 e2 hx
  simp only [Function.comp_apply] at e1
  rw [e1, e2, hF x hx]

/-- If `(1_{x_j > 0} w)⁺ = 0` a.e. then `w ≤ 0` a.e. on `{x_j > 0}`. -/
theorem section7_linear_le_of_pos_zero {n : ℕ} (j : Fin n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {p w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : p =ᵐ[μ] fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator w x - 0) 0)
    (h0 : p =ᵐ[μ] 0) : ∀ᵐ x ∂μ, 0 < x j → w x ≤ 0 := by
  filter_upwards [hp, h0] with x h1 h2 hx
  rw [indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin n) | 0 < x j} from hx), sub_zero] at h1
  have : max (w x) 0 = 0 := by rw [← h1, h2, Pi.zero_apply]
  exact (le_max_left _ _).trans this.le

/-- Zero outer trace of the test function: `Tr w₊ = Tr v₊ - Tr u₊ = x_j - φ = 0`. -/
theorem section7_linear_outer_zero {α : Type*} [MeasurableSpace α] {ν : Measure α} (S : Set α)
    {p w v u φ g : α → ℝ} (hp : p =ᵐ[ν] fun x => max (S.indicator w x - 0) 0)
    (hw : w =ᵐ[ν] fun x => v x - u x) (hv : v =ᵐ[ν] fun x => 1 * g x) (hu : u =ᵐ[ν] φ)
    (hφ : φ =ᵐ[ν] g) : p =ᵐ[ν] fun _ => (0 : ℝ) := by
  filter_upwards [hp, hw, hv, hu, hφ] with x h1 h2 h3 h4 h5
  have hz : w x = 0 := by rw [h2, h3, h4, h5, one_mul, sub_self]
  rw [h1]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, hz, sub_zero, max_self]
  · rw [indicator_of_notMem hx, sub_zero, max_self]

end PaperFormalization.Internal

end
