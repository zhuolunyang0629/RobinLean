module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace PaperFormalization.Internal

/-- Fixed full/half-ball geometry for the GT 8.36 route: `W` is the open upper half
ball of radius two, `S` the half unit ball, `T` the flat portion; `W` is open and connected,
`closure S` is compact inside `W ∪ T`, `T ⊆ ∂W`, and `dist(S, ∂W \ T) = 1`. -/
theorem gt836_fixed_geometry :
    ∀ (n : ℕ) (j : Fin n),
    let E := EuclideanSpace ℝ (Fin n)
    let W : Set E := {x ∈ Metric.ball (0 : E) 2 | 0 < x j}
    let S : Set E := {x ∈ Metric.ball (0 : E) 1 | 0 ≤ x j}
    let T : Set E := {x ∈ Metric.ball (0 : E) 2 | x j = 0}
    IsOpen W ∧ IsConnected W ∧ IsCompact (closure S) ∧
      closure S ⊆ W ∪ T ∧ T ⊆ frontier W ∧
      (⨅ x : S, ⨅ y : ↥(frontier W \ T), edist (x : E) (y : E)) = 1 := by
  intro n j
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let W : Set E := {x ∈ Metric.ball (0 : E) 2 | 0 < x j}
  let S : Set E := {x ∈ Metric.ball (0 : E) 1 | 0 ≤ x j}
  let T : Set E := {x ∈ Metric.ball (0 : E) 2 | x j = 0}
  let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
  let e : E := PiLp.single 2 j (1 : ℝ)
  have he : ‖e‖ = 1 := by
    change ‖(PiLp.single 2 j (1 : ℝ) : E)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have hecoord : e j = 1 := by simp [e]
  have heval (a : ℝ) : (a • e) j = a := by
    rw [PiLp.smul_apply, smul_eq_mul, hecoord, mul_one]
  have hp : IsLinearMap ℝ (fun x : E => x j) := by
    constructor
    · intro x y
      rfl
    · intro c x
      rfl
  have hWopen : IsOpen W := by
    change IsOpen (Metric.ball (0 : E) 2 ∩ {x : E | 0 < p x})
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const p.continuous)
  have hWconn : IsConnected W := by
    change IsConnected (Metric.ball (0 : E) 2 ∩ {x : E | 0 < p x})
    apply ((convex_ball (0 : E) 2).inter (convex_halfSpace_gt hp 0)).isConnected
    refine ⟨e, ?_⟩
    change e ∈ Metric.ball (0 : E) 2 ∩ {x : E | 0 < p x}
    constructor
    · apply Metric.mem_ball.mpr
      rw [dist_eq_norm, sub_zero, he]
      norm_num
    · change 0 < e j
      rw [hecoord]
      norm_num
  have hSbound : S ⊆ Metric.closedBall (0 : E) 1 := by
    intro x hx
    exact Metric.ball_subset_closedBall hx.1
  have hSclosed : S ⊆ Metric.closedBall (0 : E) 1 ∩ {x : E | 0 ≤ x j} := by
    intro x hx
    exact ⟨hSbound hx, hx.2⟩
  have hclosedset : IsClosed (Metric.closedBall (0 : E) 1 ∩ {x : E | 0 ≤ x j}) := by
    exact Metric.isClosed_closedBall.inter (isClosed_le continuous_const p.continuous)
  have hclosure : closure S ⊆ Metric.closedBall (0 : E) 1 ∩ {x : E | 0 ≤ x j} :=
    closure_minimal hSclosed hclosedset
  have hScompact : IsCompact (closure S) :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset isClosed_closure (fun x hx => (hclosure hx).1)
  have hclosure_union : closure S ⊆ W ∪ T := by
    intro x hx
    have hxcl := hclosure hx
    have hxnorm : dist x (0 : E) ≤ 1 := Metric.mem_closedBall.mp hxcl.1
    have hxj : 0 ≤ x j := hxcl.2
    have hxball2 : x ∈ Metric.ball (0 : E) 2 := by
      exact Metric.mem_ball.mpr (by linarith)
    by_cases hxzero : x j = 0
    · right
      exact ⟨hxball2, hxzero⟩
    · left
      exact ⟨hxball2, lt_of_le_of_ne hxj (Ne.symm hxzero)⟩
  have hTfront : T ⊆ frontier W := by
    intro x hxT
    have hxball : x ∈ Metric.ball (0 : E) 2 := hxT.1
    have hxj : x j = 0 := hxT.2
    rw [hWopen.frontier_eq]
    constructor
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hxrad : dist x (0 : E) < 2 := Metric.mem_ball.mp hxball
      let δ : ℝ := min (ε / 2) ((2 - dist x (0 : E)) / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδε : δ < ε := by
        dsimp [δ]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hδrad : dist x (0 : E) + δ < 2 := by
        have h := min_le_right (ε / 2) ((2 - dist x (0 : E)) / 2)
        dsimp [δ] at h ⊢
        linarith
      let y : E := x + δ • e
      have hyj : 0 < y j := by
        change 0 < x j + (δ • e) j
        rw [hxj, heval]
        simpa using hδpos
      have hydist : dist y x = δ := by
        rw [dist_eq_norm]
        have hvec : y - x = δ • e := by
          dsimp [y]
          abel
        rw [hvec, norm_smul, he, Real.norm_eq_abs, abs_of_pos hδpos]
        ring
      have hyball : y ∈ Metric.ball (0 : E) 2 := by
        apply Metric.mem_ball.mpr
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ = dist y x + dist x 0 := rfl
          _ = δ + dist x 0 := by rw [hydist]
          _ < 2 := by linarith
      refine ⟨y, ⟨hyball, hyj⟩, ?_⟩
      rw [dist_comm, hydist]
      exact hδε
    · intro hxW
      exact (ne_of_gt hxW.2) hxj
  have hdist : (⨅ x : S, ⨅ y : ↥(frontier W \ T), edist (x : E) (y : E)) = 1 := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε hfinite
      have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
      let δ : ℝ := min ((ε : ℝ) / 2) (1 / 4)
      have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδle : δ ≤ 1 / 4 := min_le_right _ _
      have hδε : δ < (ε : ℝ) := by
        have h := min_le_left ((ε : ℝ) / 2) (1 / 4)
        dsimp [δ] at h ⊢
        linarith
      let x : E := (1 - δ) • e
      have hxscale : 0 < 1 - δ := by linarith
      have hxnorm : dist x 0 = 1 - δ := by
        rw [dist_eq_norm, sub_zero, norm_smul, he, Real.norm_eq_abs, abs_of_pos hxscale]
        ring
      have hxball : x ∈ Metric.ball (0 : E) 1 :=
        Metric.mem_ball.mpr (by rw [hxnorm]; linarith)
      have hxj : 0 ≤ x j := by
        change 0 ≤ ((1 - δ) • e) j
        rw [heval]
        exact hxscale.le
      let xs : S := ⟨x, hxball, hxj⟩
      let y : E := (2 : ℝ) • e
      have hynorm : dist y 0 = 2 := by
        dsimp [y]
        rw [dist_eq_norm, sub_zero, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        ring
      have hyj : y j = 2 := by
        change ((2 : ℝ) • e) j = 2
        rw [heval]
      have hycl : y ∈ closure W := by
        apply Metric.mem_closure_iff.mpr
        intro η hη
        let ρ : ℝ := min (η / 2) 1
        have hρpos : 0 < ρ := lt_min (by linarith) zero_lt_one
        have hρη : ρ < η := (min_le_left _ _).trans_lt (by linarith)
        have hρle : ρ ≤ 1 := min_le_right _ _
        have hρscale : 0 < 2 - ρ := by linarith
        let z : E := (2 - ρ) • e
        have hznorm : dist z 0 = 2 - ρ := by
          dsimp [z]
          rw [dist_eq_norm, sub_zero, norm_smul, he, Real.norm_eq_abs, abs_of_pos hρscale]
          ring
        have hzball : z ∈ Metric.ball (0 : E) 2 :=
          Metric.mem_ball.mpr (by rw [hznorm]; linarith)
        have hzj : 0 < z j := by
          change 0 < ((2 - ρ) • e) j
          rw [heval]
          exact hρscale
        have hzvec : z - y = (-ρ) • e := by
          dsimp [z, y]
          rw [← sub_smul]
          congr 1
          ring
        have hzy : dist z y = ρ := by
          rw [dist_eq_norm, hzvec, norm_smul, he, Real.norm_eq_abs, abs_of_neg (by linarith)]
          ring
        refine ⟨z, ⟨hzball, hzj⟩, ?_⟩
        rw [dist_comm, hzy]
        exact hρη
      have hnotW : y ∉ W := by
        intro hy
        have hlt : dist y 0 < 2 := Metric.mem_ball.mp hy.1
        rw [hynorm] at hlt
        norm_num at hlt
      have hyfront : y ∈ frontier W := by
        rw [hWopen.frontier_eq]
        exact ⟨hycl, hnotW⟩
      have hnotT : y ∉ T := by
        rintro ⟨_, hyzero⟩
        rw [hyj] at hyzero
        norm_num at hyzero
      let ys : ↥(frontier W \ T) := ⟨y, hyfront, hnotT⟩
      have hxy : dist x y = 1 + δ := by
        rw [dist_eq_norm]
        have hvec : x - y = (-(1 + δ)) • e := by
          dsimp [x, y]
          rw [← sub_smul]
          congr 1
          ring
        rw [hvec, norm_smul, he, Real.norm_eq_abs, abs_of_neg (by linarith)]
        ring
      have hed : edist x y = ENNReal.ofReal (1 + δ) := by rw [edist_dist, hxy]
      have houter :
          (⨅ p : S, ⨅ q : ↥(frontier W \ T), edist (p : E) (q : E)) ≤
            ⨅ q : ↥(frontier W \ T), edist (xs : E) q :=
        iInf_le (fun p : S => ⨅ q : ↥(frontier W \ T), edist (p : E) (q : E)) xs
      have hinner :
          (⨅ q : ↥(frontier W \ T), edist (xs : E) q) ≤ edist (xs : E) ys :=
        iInf_le (fun q : ↥(frontier W \ T) => edist (xs : E) q) ys
      have htarget : ENNReal.ofReal (1 + δ) ≤ ENNReal.ofReal 1 + ε := by
        calc
          ENNReal.ofReal (1 + δ) ≤ ENNReal.ofReal (1 + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal 1 + ENNReal.ofReal (ε : ℝ) := by
            rw [ENNReal.ofReal_add (by norm_num) hεR.le]
          _ = ENNReal.ofReal 1 + ε := by simp
      calc
        (⨅ p : S, ⨅ q : ↥(frontier W \ T), edist (p : E) (q : E)) ≤
            ⨅ q : ↥(frontier W \ T), edist (xs : E) q := houter
        _ ≤ edist (xs : E) ys := hinner
        _ = ENNReal.ofReal (1 + δ) := by simpa [Subtype.edist_eq] using hed
          _ ≤ 1 + ε := by simpa using htarget
    · apply le_iInf
      intro x
      apply le_iInf
      intro y
      have hxnorm : dist (x : E) 0 < 1 := Metric.mem_ball.mp x.property.1
      have hycoord : 0 ≤ (y : E) j := by
        have hWcoord : closure W ⊆ {v : E | 0 ≤ v j} :=
          closure_minimal (by intro v hv; exact le_of_lt hv.2)
            (isClosed_le continuous_const p.continuous)
        exact hWcoord (frontier_subset_closure y.property.1)
      have hynorm : 2 ≤ dist (y : E) 0 := by
        by_contra h
        have hylt : dist (y : E) 0 < 2 := lt_of_not_ge h
        by_cases hyzero : (y : E) j = 0
        · exact y.property.2 ⟨Metric.mem_ball.mpr hylt, hyzero⟩
        · have hypos : 0 < (y : E) j := lt_of_le_of_ne hycoord (Ne.symm hyzero)
          have hyW : (y : E) ∈ W := ⟨Metric.mem_ball.mpr hylt, hypos⟩
          have hempty : W ∩ frontier W = ∅ := hWopen.inter_frontier_eq
          have hmem : (y : E) ∈ W ∩ frontier W := ⟨hyW, y.property.1⟩
          rw [hempty] at hmem
          exact hmem.elim
      have hxy : 1 ≤ dist (x : E) (y : E) := by
        have htri : dist (y : E) 0 ≤ dist (x : E) (y : E) + dist (x : E) 0 := by
          simpa [dist_comm] using dist_triangle (y : E) (x : E) 0
        linarith
      rw [edist_dist]
      simpa using ENNReal.ofReal_le_ofReal hxy
  exact ⟨hWopen, hWconn, hScompact, hclosure_union, hTfront, hdist⟩

end PaperFormalization.Internal
