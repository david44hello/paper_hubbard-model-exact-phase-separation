-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnRows
public import ExactHubbard.TurnIdentity
import all FixedU.GainRowPrice
import all FixedU.GainWideRow
import all FixedU.GainWindow
import all FixedU.GainMeshSum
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
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v

open HubbardPlane (formXYAt chiP sq2 scaleAvg torQAt)

omit [Mesh] in
lemma threshold_leAt {δ t : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t)
    {u w : Fin 2 → ℂ} (hu : ip u u = 1) (hw : ip w w = 1) (z : Fin 2 → ℂ) :
    formXYAt t (chiP u) (chiP w) z ≤ formXYAt δ (chiP u) (chiP w) z := by
  by_cases h : HubbardPlane.projDist (chiP u) (chiP w) ≤ δ^2
  · have hp := h.trans (pow_le_pow_left₀ hd ht 2)
    simp only [formXYAt,ite_eq_left hp,ite_eq_left h,le_refl]
  · refine (HubbardPlane.Ln.formXY_leAt t hu hw z).trans (le_of_eq ?_)
    exact (ite_eq_right h).symm

def layerQAt (t : ℝ) (n s : ℕ) (a : Fin 2) (u : T2 L → ℂ) :=
  HubbardPlane.scaleAvg n s (torQAt t (cbar l v ω) (fun x i => cbar l v ω x i * u x) a)

lemma layerQ_monoAt {δ t : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) (n s : ℕ) (a : Fin 2)
    (u : T2 L → ℂ) : layerQAt l v ω t n s a u ≤ layerQAt l v ω δ n s a u := by
  refine HubbardPlane.scaleAvg_mono n s fun k _ _ => ?_
  unfold torQAt
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    threshold_leAt hd ht (direction_unit l v ω x) (direction_unit l v ω _) _) (by positivity)

/-- The line approximation may depend on the direction. This permits using
the endpoints measured only on the lines of that direction. -/
theorem layerQ_lineAt {δ t ε : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) (he : 0 < ε)
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (a : Fin 2) (u gl gr : T2 L → ℂ) :
    layerQAt l v ω t n s a u ≤
      (1+ε) * layerQAt l v ω δ n s a (lineG l v a gl gr) +
        (1 + 1/ε) * (4/(s:ℝ)^2) * ∑ x, ‖lineG l v a gl gr x - u x‖^2 := by
  let G := lineG l v a gl gr
  let U := fun (x : T2 L) (i : Fin 2) => cbar l v ω x i * G x
  let D := fun (x : T2 L) (i : Fin 2) => (u x - G x) * cbar l v ω x i
  have hq := HubbardPlane.avg_add_leAt δ n s hn hs (cbar l v ω) U D (direction_unit l v ω) a he
  have hfun : (fun x => U x + D x) = fun x i => cbar l v ω x i * u x := by
    funext x i
    simp only [U,D,Pi.add_apply]
    ring
  have hsq (x : T2 L) : sq2 (D x) = ‖G x - u x‖^2 := by
    dsimp only [D]
    rw [Large31.sq2_mul,HubbardPlane.sq2_of_unit (direction_unit l v ω x),mul_one,norm_sub_rev]
  rw [hfun,Finset.sum_congr rfl (fun x _ => hsq x)] at hq
  exact (layerQ_monoAt l v ω hd ht n s a u).trans hq

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v

variable (r : ℕ) (a : Fin 2) (gl gr n : T2 L → ℂ)

def rowPriceAt (u : T2 L → ℂ) (C δ w β : ℝ) (s : ℕ) : ℝ :=
  (1+δ)*(
    (1+C*δ) * (endEnergy l v a gl gr + HubbardPlane.turn *
      ((1+δ)*endJump l v Y ω κ r a gl gr n +
      (1+δ⁻¹)*κ^2/(l:ℝ)^2 * endChange l v gl gr)) +
    C*δ * (w * endWeak l v Y ω κ r a gl gr + β * lineMark l v Y ω κ r a gl gr) +
    C/δ^2 * (1/((s:ℝ)*l) * endNoise l v a n)) +
  (1+1/δ) * (4/(s:ℝ)^2) * lineError l v a gl gr u

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]

omit [Mesh] in
open Classical in
/-- **Directional estimate for all rectangular cells**, for one direction and one label. -/
theorem coarse_line_quarterAt : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (W : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (gl gr n : T2 L → ℂ) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ),
    0 < δ → δ ≤ 1 / 16 → 1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ →
    2 ^ (n₀ + 3) * s₀ ≤ L → 2 * l ≤ L → 3 ≤ num l L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    scaleAvg n₀ s₀ (torQAt δ (cbar l v ω) (fun x i => cbar l v ω x i * lineG l v a gl gr x) a) ≤
      (1 + C * δ) * ((∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2 / ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2 else 0) +
        turn * ((1 + δ) * (∑ x, if WeakWall κ l v W (noFlip ω) (wallCell l v a x false) (wallCell l v a x true) then
            ‖endJ l v ω a gl gr n x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) +
          (1 + δ⁻¹) * κ ^ 2 / (l : ℝ) ^ 2 * ∑ x : T2 L, ‖gr (cellIdx l v x) - gl (cellIdx l v x)‖ ^ 2)) +
      C * δ * (w * (∑ x, if WeakB κ l v W (noFlip ω) a x then
          ‖gl (cellIdx l v (x + ee a)) - bondPhase l v ω a x * gr (cellIdx l v x)‖ ^ 2 else 0) +
        β₁ * ∑ x, if Marked 1 κ l v W (noFlip ω) x then ‖lineG l v a gl gr x‖ ^ 2 else 0) +
      C / δ ^ 2 * (1 / (s₀ * l) * ∑ x : T2 L, (‖n (wallCell l v a x false)‖ + ‖n (wallCell l v a x true)‖) ^ 2) := by
  obtain ⟨C, hC, H⟩ := Ln.line_dir_quarterAt
  refine ⟨C, hC, ?_⟩
  intro _ L _ l κ v W ω a gl gr n δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hκ hκδ hls hLL hL h3 hwl hw hβ hβs
  have hC0 : 0 < C := by linarith
  have hf : ∀ z : T2 L, ¬Flipped l v (noFlip ω) z := fun z h => Finset.notMem_empty z h
  have h := H L (coarseD 1 κ l v W ω a gl gr n) δ n₀ s₀ w β₁ hδ hδC hn hn1 hl le_rfl hκ hκδ hls hLL hwl hw hβ hβs (by
    intro x hx
    have hd : DropB κ l v W (noFlip ω) a x := hx.1
    refine ⟨Or.inr ⟨hf x, a, Or.inl ⟨hd, fun h => hf _ h.1⟩⟩, Or.inr ⟨hf _, a, Or.inr ⟨?_, fun h => hf _ h.1⟩⟩⟩
    change DropB κ l v W (noFlip ω) a (x + ee a - ee a)
    rwa [add_sub_cancel_right])
  have e1 := coarseD_EgS (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL (le_refl 1)
  have e2 := coarseD_EjW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL hδ
  have e3 := coarseD_EgW (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL
  have e4 := coarseD_EnW (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n)
  have e5 := coarseD_EnS (b := 1) (κ := κ) (l := l) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) le_rfl
  have e6 := coarseD_EnK (b := 1) (κ := κ) (v := v) (W := W) (ω := ω) (a := a) (gl := gl) (gr := gr) (n := n) hl hL h3
  have hα : (0 : ℝ) ≤ turn := turn_nn
  rw [e5, e6, mul_zero, add_zero, add_zero] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hα)) (by positivity)
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e3 hw.le) ?_) (by positivity)
    exact le_refl _
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (by positivity)) (by positivity)

omit [Mesh] in
theorem row_price_quarterAt : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (l r : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (gl gr n u : T2 L → ℂ) (δ : ℝ) (n₀ s : ℕ) (w β : ℝ),
    0 < δ → δ ≤ 1/16 → 1/δ^3 ≤ 64 * n₀ → 1 ≤ n₀ → 1 ≤ s →
    5 ≤ l → 0 < κ → κ ≤ δ^2 → (l:ℝ)/δ^4 ≤ s →
    2^(n₀+3)*s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    1/δ^3 ≤ w*l → 0 < w → 0 < β → 1 ≤ δ*β*s →
    layerQAt l v ω (1/16) n₀ s a u ≤ rowPriceAt l v Y ω κ r a gl gr n u C δ w β s := by
  obtain ⟨C,hC,h⟩ := coarse_line_quarterAt
  refine ⟨C,hC,?_⟩
  intro _ L _ l r κ v Y ω a gl gr n u δ n₀ s w β hd hd1 hn hn1 hs hl hk hk' hls hL hL' h3 hw hw' hb hb'
  have hco := h L l κ v (wildWall r l v Y ω κ) ω a gl gr n δ n₀ s w β
    hd hd1 hn hn1 hl hk hk' hls hL hL' h3 hw hw' hb hb'
  exact (layerQ_lineAt l v ω hd.le hd1 hd hn1 hs a u gl gr).trans
    (add_le_add (mul_le_mul_of_nonneg_left hco (by positivity)) le_rfl)

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

lemma cover_meshAt [Mesh] (W : Window) (l : ℕ) (F : Fam L) (B : ℝ)
    (h : Covers (fun v Y ω => ∑ a, layerQAt l v ω W.δ W.n W.s a (amplAt l v Y (F Y) ω)) B) :
    ∑ v, meshQAt W l v F ≤ (L:ℝ)^2 * B := by
  obtain ⟨H,hH,hi,hs⟩ := h
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) hs
  rw [← integral_finsetSum _ fun Y _ => hi v Y]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    (integrable_finsetSum _ fun Y _ => hi v Y)
    (Filter.Eventually.of_forall fun ω => Finset.sum_le_sum fun Y _ => hH v Y ω)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    HubbardPlane.scaleAvg_nonneg _ _ fun _ =>
      HubbardPlane.torQ_nonnegAt _ _ _ (direction_unit l v ω) _ _

/-- Sum over both directions before measuring. The same numerical bound
works for the full tolerance range, including the shortest allowed windows. -/
theorem mesh_le_costAt : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ κ δ : ℝ) (F : Fam L) (W : Window) (B : Bill),
    0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < κ → κ ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    Paid (bothAt b l K θ κ F) B →
    ∑ v, meshQAt W l v F ≤ (L:ℝ)^2 *
      B.costAt C (δ/4) (weakWeight (δ/4) l) (markWeight (δ/4) W.s) κ l W.s := by
  obtain ⟨C,hC,h⟩ := row_price_quarterAt
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ κ δ F W B hd hd' hn hn1 hs hδ hl hk hk' hls hL hL' h3 hp
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  let d := δ/4
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/16 := by unfold d; linarith
  have hn' : 1/d^3 ≤ 64 * W.n := by
    rw [div_le_iff₀ (by positivity)]
    unfold d
    linarith only [hn]
  have hw : 0 < weakWeight d l := by unfold weakWeight; positivity
  have hb : 0 < markWeight d W.s := by unfold markWeight; positivity
  have hw' : 1/d^3 ≤ weakWeight d l * l := by unfold weakWeight; rw [div_mul_cancel₀ _ hlr.ne']
  have hb' : 1 ≤ d * markWeight d W.s * W.s := by unfold markWeight; field_simp; exact le_rfl
  apply cover_meshAt
  refine (hp.costAt (show 0 ≤ C by linarith) hd0 hw.le hb.le κ l W.s hlr.le hsr.le).weaken ?_ le_rfl
  intro v Y ω
  rw [hδ,bothAt,Bill.cost_bothAt]
  refine Finset.sum_le_sum fun a _ => ?_
  exact h L l (8*b+4) κ v Y ω a
    (gl31 b l K θ κ v Y (F Y) ω a) (gr31 b l K θ κ v Y (F Y) ω a)
    (n31 b l κ v Y (F Y) ω) (amplAt l v Y (F Y) ω) d W.n W.s _ _
    hd0 hd1 hn' hn1 hs hl hk hk' hls hL hL' h3 hw' hw hb hb'

end SquareTJ.Large31
