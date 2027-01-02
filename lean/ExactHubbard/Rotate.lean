-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Assembly
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped Classical
namespace Assemble
variable {d : Dim} {U c C D κ : ℝ} {n : ℕ}
variable {P Q R : Series d} {F : Probe d → Series d}

/-- The recipes and the same unitary are fixed before any perturbation. -/
def DataAt (L : ℕ) [NeZero L] (P Q : Series d) (F : Probe d → Series d)
    (U c C κ : ℝ) (n : ℕ) (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) : Prop :=
  ∃ A B : Family d L, Agrees P A ∧ Agrees Q B ∧
    Dressed Y A B U c C κ n ∧ Transforms Y U C κ F

lemma choose_rotation (h : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∃ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L, DataAt L P Q F U c C κ n Y) :
    ∃ Y : Rotations d, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    DataAt L P Q F U c C κ n (Y L) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hy (L : ℕ) [NeZero L] : ∃ Y : Vec d L ≃ₗᵢ[ℂ] Vec d L,
      N ≤ L → IsEvenTorusSize L → DataAt L P Q F U c C κ n Y := by
    by_cases hb : N ≤ L ∧ IsEvenTorusSize L
    · obtain ⟨Y,hY⟩ := hN L hb.1 hb.2
      exact ⟨Y,fun _ _ => hY⟩
    exact ⟨LinearIsometryEquiv.refl ℂ _,fun h t => (hb ⟨h,t⟩).elim⟩
  exact ⟨fun L [NeZero L] => (hy L).choose,
    (eventually_ge_atTop N).mono fun L hL _ => (hy L).choose_spec hL⟩

lemma lift_control {L : ℕ} [NeZero L] {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}
    (hc : 0 < c) (hC : 0 < C) (hD : Grad.constant c C ≤ D) (hu : 0 < U)
    (h : DataAt L P Q F U c C κ n Y) : RotationControl (d := d) Y U D := by
  obtain ⟨A,B,_,_,hd,_⟩ := h
  obtain ⟨hx,hy,hg⟩ := Grad.rotation_control hc hC hu hd
  refine ⟨hx,hy,fun χ Δ hΔ hχ hq => (hg χ Δ hΔ hχ hq).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hD hu.le) hΔ) (Nat.cast_nonneg _)

def errorWeight (C U η : ℝ) (r : ℕ) :=
  C/U^2 + 1/U^2 + C/U * (Real.exp (2*r) * (η/U)) + Real.exp (2*r) * (η/U)

theorem for_probe (hc : 0 < c) (hC : 0 < C) (hD : Rates.base c C ≤ D) (hu : 0 < U)
    (hl : 1 ≤ Real.log U) (hz : Real.log U^4/U ≤ 1) (hk : c/Real.log U ≤ κ)
    (hk' : κ ≤ 1) (hr : rate d U ≤ κ) (hn : ((2:ℝ)/3)^n ≤ 1/U^2)
    (hp : Shapes P) (hq : Shapes Q) (hf : ∀ T, Shapes (F T)) (hs : Shapes R)
    (hb : ∀ L : ℕ, ∀ [NeZero L], 6 < L → IsEvenTorusSize L → Agrees R (second d L U))
    {Y : Rotations d} (hy : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      DataAt L P Q F U c C κ n (Y L))
    {r : ℕ} {η : ℝ} (he : 0 ≤ η) {W : Probe d} (hw : Allowed W r (η/U)) :
    ∃ Z : Interaction d, Z.Bounds U 8300 (D * Real.log U ^ 4 / U + Rates.probe c C r * η) ∧
      Realizes Y W Z U := by
  let Z := package P Q R (F W) W U
  have hshort : Shapes Z.short := diff_shapes hs (Pair.core_shapes d U)
  have hlong : Shapes Z.tail :=
    sum_shapes (sum_shapes (sum_shapes (diff_shapes hp hs) hq) (hf W)) W.shapes
  have hk₀ := (div_pos hc (zero_lt_one.trans_le hl)).trans_le hk
  have hboth : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      Z.BoundsAt U 8300 (D * Real.log U ^ 4 / U + Rates.probe c C r * η) L ∧
      onorm (d := d) (conjugate (Y L) (hubbardModelOp (torusGraph d.toNat L) U +
        total (terms W L)) - Z.ham U L) ≤ torusSites d L *
        (errorWeight C U η r * Real.exp (-(κ * ((L-1:ℕ):ℝ)))) := by
    filter_upwards [hy,eventually_gt_atTop 6,eventually_gt_atTop (2*r)] with L hY hL hsize
    intro inst htor
    obtain ⟨A,B,ha,hb',hd,htrans⟩ := hY htor
    have hw' := hw.2 L htor hsize
    obtain ⟨X,hX,_,hx,_,ht,hwt⟩ := htrans W (by have := hw.1; omega) (terms W L)
      (fun _ _ => rfl) (fun _ h => beyond h) hw'.1 hw'.2.1 hw'.2.2.1
    have hb₀ := hb L hL htor
    have hA : Agrees Z.short (Pair.short d L U) := diff_agrees hb₀ (Pair.core_agrees U (by omega))
    obtain ⟨heq,hreg,hsmall⟩ := Pair.short_properties hu (by omega) hshort hA
    have htail := remainder_agrees (W := W) ha hb' hb₀ hX
    have hW := probe_weight hw htor hsize
    have hB := hd.offSmall.trans hn
    constructor
    · have hterm := hd.terms
      have hherm := remainder_symm hterm.2.2.1 hterm.2.2.2.1 hx hw'.2.1 U
      refine ⟨hreg,restrict_good hlong htail hherm,hsmall,fun x => ?_⟩
      change moment (rate d U) (restrict Z.tail L) x ≤ _
      rw [restrict_agrees htail]
      exact long_bound hc hC hD hu hl hz hk hk' hr he hd.correction hB hW hwt x
    · rw [exact_identity hd Z heq ht htail]
      apply tail_onorm _ _ hk₀.le
      have hv := (weight_add κ _ _).trans (add_le_add hd.correction hB)
      have hx' := hwt.trans (mul_le_mul_of_nonneg_left hW (by positivity))
      have hwκ := (weight_mono (by linarith : κ ≤ 2) (terms W L)).trans hW
      exact (weight_add κ _ _).trans (add_le_add
        ((weight_add κ _ _).trans (add_le_add hv hx')) hwκ)
  refine ⟨Z,⟨hshort,hlong,hboth.mono fun _ h _ heven => (h heven).1⟩,?_⟩
  intro δ hδ
  filter_upwards [hboth,(volume_tail d hk₀ (errorWeight C U η r)).eventually
    (gt_mem_nhds hδ)] with L h hsmall
  intro inst ht
  exact (h ht).2.trans hsmall.le

theorem effective (d : Dim) : EffectiveLaw d := by
  obtain ⟨c,C,M,hc,hC,_,h⟩ := periodic_rotation d
  let D := max (Grad.constant c C) (Rates.base c C)
  refine ⟨8300,D,by norm_num,(Grad.constant_pos hc hC).trans_le (le_max_left _ _),
    Rates.probe c C, Rates.probe_pos hc hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    zSmall.eventually (gt_mem_nhds zero_lt_one),Rates.small_rate d hc,Rates.depth_error d hc hC]
    with U hU hu hl hz hr hn
  let n := ADHH.steps U (54 * Real.pi * M)
  let κ := 1 / (1 + Real.log (n+1))
  obtain ⟨_,hN,hk,P,Q,hp,hq,F,hf,hL⟩ := hU
  have hk' : κ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (le_add_of_nonneg_right (Real.log_nonneg (by simp))) |>.trans (by norm_num)
  obtain ⟨R,hs,hb⟩ := bond_recipe d U
  obtain ⟨Y,hy⟩ := choose_rotation (P := P) (Q := Q) (F := F)
    (U := U) (c := c) (C := C) (κ := κ) (n := n) hL
  refine ⟨Y,hy.mono (fun _ h _ ht => lift_control hc hC (le_max_left _ _) hu (h ht)),?_⟩
  intro r _ η he W hw
  exact for_probe hc hC (le_max_right _ _) hu hl hz.le hk hk' (hr.trans hk)
    (hn _ _ hk hN) hp hq hf hs hb hy he hw

end Assemble

theorem lemma_2_1_proved : lemma_2_1 := Assemble.effective

end ExactHubbard
