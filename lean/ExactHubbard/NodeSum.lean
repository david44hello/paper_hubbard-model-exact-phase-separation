-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NodeMoment
public import ExactHubbard.SupportVolume
public import WeakExchange.Absorb
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {Z : Interaction d} {U b c C C₀ ε S : ℝ} {i : ℕ} {a : V d L}

lemma combined_terms (hA : Z.BoundsAt U C₀ ε L) : GoodTerms (Z.term L) := by
  obtain ⟨⟨ha,hs,hc⟩,⟨hb,ht,hd⟩,_,_⟩ := hA
  refine ⟨?_,fun T => (hs T).add (ht T),fun _ _ hu T => (hc _ _ hu T).add (hd _ _ hu T)⟩
  intro T
  obtain ⟨h₁,h₂,h₃⟩ := ha T
  obtain ⟨h₄,h₅,h₆⟩ := hb T
  refine ⟨?_,?_,h₃.add_left h₆⟩
  · intro h
    by_cases hz : restrict Z.short L T = 0
    · exact h₄ (by simpa [Interaction.term,hz] using h)
    · exact h₁ hz
  · intro x hx σ
    exact ⟨(h₂ x hx σ).1.add_left (h₅ x hx σ).1,(h₂ x hx σ).2.add_left (h₅ x hx σ).2⟩

def oscSum (Z : Interaction d) (β : Occupation d L → ℝ) (X : Occupation d L) :=
  ∑ T, onorm (d := d) (Z.term L T) * Osc (d := d) β X T ^ 2

lemma oscillations (hC : tailCost C) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (ht : G.scale U 0 ≤ S+1)
    (hr : rateOK d U S) (hc₀ : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hA : Z.BoundsAt U C₀ ε L) (hcan : G.Canonical) (hq : 2*G.q ≤ L)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12)) (low : Bool) (X : Occupation d L) :
    oscSum Z (G.testAngle U b c i a low) X ≤
      G.coeff U b c i a low X * (nodeConst d C C₀ * exchangeJ U * (G.support i a).card) := by
  let w := fun T : SetOfSites d L => onorm (d := d) (Z.term L T) * G.surcharge U b c i T.card
  have hw (T) : 0 ≤ w T := mul_nonneg (onorm_nonneg _) (by unfold surcharge; positivity)
  have h := touch_sum (G.support i a) w (nodeConst d C C₀ * exchangeJ U) hw
    (fun x _ => G.node_moment hC hu hb hc h₁ ht hr hc₀ hε hA x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (G.coeff_nn U b c i a low X))
  rw [oscSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  split
  · rename_i hd; rw [G.osc_zero _ _ _ _ hd,mul_zero,mul_zero]
  · by_cases hz : Z.term L T = 0
    · simp [w,hz,onorm]
    have he := (combined_terms hA).1 T
    have hm := G.osc_price hcan hq hi ha hu hb hK low X (he.1 hz)
    exact (mul_le_mul_of_nonneg_left hm (onorm_nonneg _)).trans_eq (mul_left_comm _ _ _)

lemma volume_budget (d : Dim) (hu : 0 < U) (hR : 1 ≤ polaronR d U) :
    exchangeJ U * polaronR d U ^ d.toNat ≤ 1 := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hp := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hx := Absorb.polaronR_sq_mul_exchange d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hx
  calc
    _ ≤ (polaronR d U ^ 2 * exchangeJ U) * polaronR d U ^ d.toNat :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hj.le (one_le_pow₀ hR)) hp.le
    _ = 1 := by rw [hx,inv_mul_cancel₀ hp.ne']

lemma support_budget (hu : 0 < U) (hR : 1 ≤ polaronR d U) (hi : i ≤ G.k)
    (ha : a ∈ G.centers i) :
    exchangeJ U * (G.support i a).card ≤ 4^d.toNat * G.scale U i ^ d.toNat := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  apply (mul_le_mul_of_nonneg_left (G.support_volume hi ha) hj.le).trans
  rw [← G.scale_identity hu,mul_pow]
  have hl := G.positive_scale hu i
  have h := mul_le_mul_of_nonneg_left (volume_budget d hu hR)
    (show 0 ≤ 4^d.toNat * G.scale U i ^ d.toNat by positivity)
  linarith only [h]

end ExactHubbard.Layout
