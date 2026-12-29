-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import WeakExchange.JointEdgeCap
public import WeakExchange.FieldControl
import Mathlib

/-! The field versions of the arc, weight and bond bounds from [J],
revision c5163b4efcea824ee82f9184bb3ce7d4b0aca2ea. The original versions
remain in JointArcStep, JointWeightStep and JointEdgeCap. -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open GluePrice Whitney
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder
namespace Side
variable {d : Dim} {L : ℕ} [NeZero L] {R w : ℝ} {W : Region d L}
  {x : Sites d L} {u : Spinor}

theorem arc_step_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1)
    (hpos : seaWeightOne R w (blochVec u) W N n x ≠ 0 ∨
      seaWeightOne R w (blochVec u) W N n (x + Pi.single a 1) ≠ 0) :
    let t := turnedDirOne R w u W n
    R * vecNorm (t (x + Pi.single a 1) - t x) ≤ 24/w := by
  intro t
  let y := x + Pi.single a 1
  have hw : 0 < w := by linarith [hW]
  have hr : 0 < R := by linarith [hR]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  by_cases hx₁ : 3*w ≤ rescaledDist R W x
  · exact step_arc_far hR hW hu hn hx₁ (by rwa [torusMaxDist_comm'])
  rw [vecNorm_sub_comm]
  by_cases hy₁ : 3*w ≤ rescaledDist R W y
  · exact step_arc_far hR hW hu hn hy₁ ha
  have he (z) (hz : rescaledDist R W z < 3*w)
      (hp : seaWeightOne R w (blochVec u) W N n z ≠ 0) :
      w < rescaledDist R W z ∧ gWeight R N z ≠ 0 ∧
      1/w < vecNorm (n z + blochVec u) := by
    have ht := active_near hr hw hp hz
    rw [seaWeightOne,ite_eq_left (by linarith)] at hp
    exact ⟨ht.2.1, right_ne_zero_of_mul (left_ne_zero_of_mul hp),ht.2.2⟩
  rcases hpos with h|h
  · obtain ⟨hu₁,hg,hv⟩ := he x (lt_of_not_ge hx₁) h
    exact step_arc_gap hR hW hu hn ha W (.inl hv) (hfield (.inl hu₁) (.inl hg))
  · obtain ⟨hu₁,hg,hv⟩ := he y (lt_of_not_ge hy₁) h
    exact step_arc_gap hR hW hu hn ha W (.inr hv) (hfield (.inr hu₁) (.inr hg))

theorem weight_step_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (p : Fin 3 → ℝ) :
    let ψ := seaWeightOne R w p W N n
    let y := x + Pi.single a 1
    R * |ψ x - ψ y| ≤ 4 ∧ (regularBond R w N p n x y → R * |ψ x - ψ y| ≤ 4/w) := by
  intro ψ y
  have hr : 0 < R := by linarith [hR]
  have hw : 0 < w := by linarith [hW]
  have hw₂ : 2 ≤ w := by linarith [hW]
  have ha : torusMaxDist x y ≤ 1 := torusMaxDist_add_single_le_one x a
  by_cases h : w < rescaledDist R W x ∨ w < rescaledDist R W y
  swap
  · push Not at h
    have hx₀ : ψ x = 0 := seaWeightOne_of_le_w hw p N n h.1
    have hy₀ : ψ y = 0 := seaWeightOne_of_le_w hw p N n h.2
    rw [hx₀,hy₀,sub_zero,abs_zero,mul_zero]
    exact ⟨by norm_num,fun _ => by positivity⟩
  by_cases hg : gWeight R N x ≠ 0 ∨ gWeight R N y ≠ 0
  swap
  · push Not at hg
    have he (z : Sites d L) (hz : gWeight R N z = 0) :
        ψ z = ramp01 (rescaledDist R W z - 4*w) := by
      unfold ψ
      rw [seaWeightOne_eq_max hw,hz,mul_zero,zero_mul,max_eq_right (ramp01_mem_Icc _).1]
    constructor
    · rw [he x hg.1,he y hg.2]
      have hb := abs_ramp01_sub_le (rescaledDist R W x - 4*w) (rescaledDist R W y - 4*w)
      rw [sub_sub_sub_cancel_right] at hb
      have h₁ := hb.trans (abs_rescaledDist_sub_le hr W x y)
      have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
      rw [mul_div_cancel₀ _ hr.ne'] at h₂
      exact h₂.trans (le_trans (by exact_mod_cast ha) (by norm_num : (1:ℝ) ≤ 4))
    · intro hb
      exact (zero_ne_one (hg.1.symm.trans hb.1)).elim
  have hs : R * vecNorm (n x - n y) ≤ 3/w^3 := hfield h hg
  have he : R*w*vecNorm (n x - n y) ≤ 1/w := by
    rw [mul_comm R,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs hw.le).trans ?_
    field_simp
    linarith [hW]
  constructor
  · refine (seaWeightOne_lipschitz_global hr hw₂ p W N n ha).trans ?_
    linarith [(div_le_one hw).mpr (by linarith : 1 ≤ w)]
  · intro hb
    refine (seaWeightOne_lipschitz_good hr hw p W N n ha hb.1 hb.2.1 hb.2.2).trans ?_
    refine (add_le_add le_rfl he).trans ?_
    field_simp
    linarith [Real.pi_lt_four]

theorem bond_cap_field {N : Region d L} {n : Sites d L → Fin 3 → ℝ}
    (hR : 1 ≤ R) (hW : 24 ≤ w) {a : Fin d.toNat}
    (hfield : FieldControl R w W N n x a) (hu : sq2 u = 1) (hn : ∀ z, vecNormSq (n z) = 1) :
    let y := x + Pi.single a 1
    sideBond R w u W N n x y ≤ edgeCap d ∧
      (regularBond R w N (blochVec u) n x y → sideBond R w u W N n x y ≤ edgeCap d/w^2) := by
  intro y
  have hw : 0 < w := by linarith [hW]
  have hr : 0 < R := by linarith [hR]
  have hxy := weight_step_field hR hW hfield (blochVec u)
  have hbound (c : ℝ) (hc : R * |seaWeightOne R w (blochVec u) W N n x -
      seaWeightOne R w (blochVec u) W N n y| ≤ c) :
      sideBond R w u W N n x y ≤ c^2 + (192 + seaPartGradConst d)/w^2 :=
    edge_bound d _ hr hw (seaWeightOne_mem_Icc ..) (seaWeightOne_mem_Icc ..) hc
      (arc_step_field hR hW hfield hu hn)
  constructor
  · refine (hbound 4 hxy.1).trans ?_
    have he : (192 + seaPartGradConst d)/w^2 ≤ 192 + seaPartGradConst d :=
      div_le_self (by linarith [seaPartGradConst_pos d]) (one_le_pow₀ (by linarith [hW]))
    unfold edgeCap
    linarith
  · intro hg
    refine (hbound (4/w) (hxy.2 hg)).trans_eq ?_
    unfold edgeCap
    ring

end Side
end WeakExchange.JointState
