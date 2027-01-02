-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnBill
public import ExactHubbard.SharpEnergy
import all FixedU.GainInner
import all FixedU.GainResidual
import all FixedU.GainLeading
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v
open HubbardPlane (turn alphaSharp kappaSharp)

variable (F : Fam L) (b : ℕ) (κ δ : ℝ)

def internalAt :=
  let k := (Real.log (l:ℝ))⁻¹ ^ 3
  ∑ Z, (adjustedSharp l v F b k δ Z + turn * avgG l v F b k Z)

lemma split_numberAt {δ f G R K : ℝ} (hd : δ ≤ alphaSharp-turn)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (h : f + (1 - δ/1024) * alphaSharp * G + R ≤ K) :
    f + turn * G + reserve * (R + G) ≤ K := by
  have he : turn + reserve ≤ (1 - δ/1024) * alphaSharp := by
    have h := turn_hi
    unfold reserve
    have h0 := turn_nn.trans turn_hi.le
    have h1 := mul_le_mul_of_nonneg_right hd h0
    have h2 := mul_le_of_le_one_right (sub_nonneg.mpr turn_hi.le)
      (show alphaSharp ≤ 1 by linarith only [HubbardPlane.sharp_bound])
    linarith only [h1,h2,h]
  have hr : reserve ≤ 1 := by
    unfold reserve
    linarith only [turn_nn,HubbardPlane.sharp_bound]
  linarith only [h,mul_le_mul_of_nonneg_right he hG,mul_le_mul_of_nonneg_right hr hR]

theorem internal_oneAt (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hg₀ : δ ≤ alphaSharp-turn) :
    adjustedSharp l v F b κ δ Y + turn * avgG l v F b κ Y +
      reserve * (avgR l v F κ Y + avgG l v F b κ Y) ≤
      ∑ a, ∑ x, sqn (hopVec (F Y) a x) := by
  have h := (energy_splitSharp b l v Y (useCell l v Y κ) (F Y)
    hb hl hL hf (δ/1024) (by positivity) (by linarith)).2.2.2.2
  refine (split_numberAt hg₀ (avgG_nn l v Y F b κ) (avgR_nn l v Y F κ) h).trans ?_
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sqnG_nonneg _

/-- Retain a uniform positive multiple of the exact remainder, at the
chosen planar coefficient. -/
theorem internal_keeps_XAt (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hg₀ : δ ≤ alphaSharp-turn) :
    internalAt l v F b δ + reserve * meshX l b v F ≤ kinG F := by
  let k := (Real.log (l:ℝ))⁻¹ ^ 3
  have hx : meshX l b v F ≤ ∑ Z, (avgR l v F k Z + avgG l v F b k Z) :=
    kept_le l v F b k hl hb hL hf
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx reserve_pos.le)) ?_
  unfold internalAt
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun Z _ => internal_oneAt l v Z F b k δ hl hb hL (hf Z) hd hd' hg₀

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}

theorem internal_mean_leAt (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4) (hg₀ : δ ≤ HubbardPlane.alphaSharp-turn) :
    volumeMean (fun v => internalAt l v F b δ) ≤ kinG F := by
  have hv (v : T2 L) : internalAt l v F b δ ≤ kinG F := by
    refine Finset.sum_le_sum fun Y _ => ?_
    refine le_trans (le_add_of_nonneg_right ?_)
      (internal_oneAt l v Y F b (wallK l) δ hl hb hL (hf Y) hd hd1 hg₀)
    exact mul_nonneg reserve_pos.le (add_nonneg (avgR_nn ..) (avgG_nn ..))
  have hL0 := NeZero.pos L
  unfold volumeMean
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square,mul_comm]

/-- The four remaining estimates at one choice of the scales. The leading
terms have to be bounded together to preserve the coefficient of the jump. -/
structure ResidualAt (P : Bills L) (A d l s T I : ℝ) : Prop where
  energy : ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ Covers (amount P Bill.free) e ∧
    Covers (amount P Bill.jump) j ∧ e + turn*j ≤ I + A*d*T
  weak : Covers (amount P Bill.weak) (d^3*l*T)
  error : Covers (amount P Bill.error) (d*s*l*T)

theorem pay_residualAt {A d s T I : ℝ}
    (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (ha : 0 ≤ A) (hd1 : d ≤ 1) (hls : (l:ℝ) ≤ d*s)
    (ht : 0 ≤ T) (hi : I ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (h : ResidualAt (bothAt b l K θ κ F) A d l s T I)
    (hn : Covers (amount (bothAt b l K θ κ F) Bill.noise) (d^3*s*l*T))
    (hw : ∑ v, wallBudget l v κ (8*b+4) F ≤ (L:ℝ)^2 * (d*s*l*T)) :
    ∃ e j : ℝ, 0 ≤ e ∧ 0 ≤ j ∧ e + turn*j ≤ I + A*d*T ∧
      Paid (bothAt b l K θ κ F) (limitBill A d l s T e j) := by
  obtain ⟨e,j,he,hj,he',hj',hu⟩ := h.energy
  have hm : e ≤ (1+A)*T := by
    have hα : 0 ≤ turn := turn_nn
    linarith only [hu,hi,mul_nonneg hα hj,mul_le_mul_of_nonneg_right hd1 (show 0 ≤ A*T by positivity)]
  have hc := variation_cover l hl hL he'
  have hx := exception_cover hl hL hf hw
  have hw' := marks_cover hl hL hk hk1 hc h.error hx
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  exact ⟨e,j,he,hj,hu,he',hj',hc,h.weak,
    hw'.weaken (fun _ _ _ => le_rfl) (limit_mark_ok ha hlr hls ht hm),hn,h.error⟩

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}

lemma mean_splitAt (δ : ℝ) :
    volumeMean (fun v => internalAt l v F b δ) =
      freeMeanSharp b l (wallK l) δ F + turn * gradMean b l (wallK l) F := by
  unfold volumeMean internalAt freeMeanSharp gradMean
  simp only [volumeMean,Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc,wallK]

omit [Mesh] in
lemma preserve_coeffAt {e j f g T δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1/4) (hp : 0 ≤ e) (hg : 0 ≤ g)
    (hm : f + turn*g ≤ T) (ht : 0 ≤ T)
    (he : e ≤ (1+2*δ)*f + δ*T) (hj : j ≤ (1+6*δ)*g + δ*T) :
    e + turn*j ≤ f + turn*g + 64 * (δ/4) * T := by
  have hpos := mul_nonneg turn_nn hg
  have hlow : -δ*T ≤ f := by
    by_cases hf : f < 0
    · linarith only [he,hp,mul_nonpos_of_nonneg_of_nonpos hd.le hf.le]
    · exact le_trans (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)) (le_of_not_gt hf)
  have hcap : turn*g ≤ 2*T := by linarith only [hm,hlow,mul_le_mul_of_nonneg_right hd1 ht,ht]
  have htop : f ≤ T := by linarith only [hm,hpos]
  linarith only [he,mul_le_mul_of_nonneg_left hj turn_nn,
    mul_le_mul_of_nonneg_right turn_one (mul_nonneg hd.le ht),mul_le_mul_of_nonneg_left htop hd.le,
    mul_le_mul_of_nonneg_left hcap hd.le,mul_nonneg hd.le ht]

theorem residual_introAt {δ T : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4) (hg₀ : δ ≤ HubbardPlane.alphaSharp-turn)
    (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (ht : kinG F ≤ T) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (he : Covers (amount (bothAt b l K θ (wallK l) F) Bill.free)
      ((1+2*δ)*freeMeanSharp b l (wallK l) δ F + δ*T))
    (hj : Covers (amount (bothAt b l K θ (wallK l) F) Bill.jump)
      ((1+6*δ)*gradMean b l (wallK l) F + δ*T))
    {s : ℝ}
    (hw : Covers (amount (bothAt b l K θ (wallK l) F) Bill.weak) ((δ/4)^3*l*T))
    (hr : Covers (amount (bothAt b l K θ (wallK l) F) Bill.error) (δ/4*s*l*T)) :
    ResidualAt (bothAt b l K θ (wallK l) F) 64 (δ/4) l s T
      (volumeMean (fun v => internalAt l v F b δ)) := by
  have hm := (internal_mean_leAt hl hb hL hf hd hd1 hg₀).trans ht
  rw [mean_splitAt] at hm
  have hn := envelope_nonneg he (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endEnergy]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hn' := envelope_nonneg hj (by
    intro v Y ω
    simp only [amount,bothAt,Bill.both,billAt,endJump]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  refine ⟨⟨_,_,hn,hn',he,hj,?_⟩,hw,hr⟩
  rw [mean_splitAt]
  exact preserve_coeffAt hd hd1 hn gradMean_nn hm ((kinG_nonneg _).trans ht) le_rfl le_rfl

end SquareTJ.Large31
