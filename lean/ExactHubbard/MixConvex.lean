-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Envelope
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {K : ℝ} {f : ℕ → ℕ → ℝ}

def roundedCount (d : Dim) (x : ℝ) (L : ℕ) := ⌊x * torusSites d L⌋₊

lemma rounded_le_two (d : Dim) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (L : ℕ) :
    roundedCount d x L ≤ 2 * torusSites d L := by
  have h : (roundedCount d x L:ℝ) ≤ 2 * torusSites d L :=
    (Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _))
  exact_mod_cast h

lemma rounded_limit (d : Dim) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L => dens d L (roundedCount d x L)) atTop (𝓝 x) := by
  simpa only [dens,roundedCount,firstCount,boxCount,torusSites,Nat.div_one,
    Nat.cast_one,Nat.cast_pow,one_pow,div_one] using
    (ratio_first (by cases d <;> decide : 0 < d.toNat) (by decide : 0 < (1:ℕ)) hx)

theorem Mix.convex (H : Mix d K f) :
    ConvexOn ℝ (Set.Icc 0 2) (envelope d K f) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  have hl := rounded_limit d hx.1
  have hr := rounded_limit d hy.1
  have hmix := (hl.const_mul a).add (hr.const_mul b)
  obtain ⟨L,hL,hm,hx',hy',hxδ,hyδ,hδ⟩ := choose_even
    ((H.mix δ hd).and ((H.uniform x hd).and ((H.uniform y hd).and
       (((mod_cont K hl).eventually (gt_mem_nhds hd)).and
        (((mod_cont K hr).eventually (gt_mem_nhds hd)).and
          ((mod_cont K hmix).eventually (gt_mem_nhds hd)))))))
  have hn := rounded_le_two d hx L
  have hk := rounded_le_two d hy L
  have hcap := move_cap H.nonneg (hm hL _ hn _ hk a b ha hb hab) (a*x+b*y)
  have h₁ : f L (roundedCount d x L) ≤ envelope d K f x + 2*δ := by
    linarith only [(abs_le.mp (hx' hL _ hn)).2, hxδ]
  have h₂ : f L (roundedCount d y L) ≤ envelope d K f y + 2*δ := by
    linarith only [(abs_le.mp (hy' hL _ hk)).2, hyδ]
  apply (csInf_le (H.bdd _) hcap).trans
  have hd' : ε = 4*δ := by unfold δ; ring
  linarith only [hδ,hd',mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun t : ℝ => t * δ) hab]

end ExactHubbard.Full
