-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BondAlgebra
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L} {ψ : Vec d L}

lemma projection_count (S : SetOfSites d L) (k : ℕ)
    (hp : ψ ∈ projectedSpace (V d L)) :
    localDoublonProj (d := d) S k ψ = if k = 0 then ψ else 0 := by
  ext X
  rw [localDoublonProj_apply]
  by_cases h : NoDouble X
  · have hem : doublons (d := d) X = ∅ := by ext z; simp [doublons,h z]
    by_cases hk : k = 0 <;> simp [hem,hk,eq_comm]
  · split_ifs <;> simp [hp X h]

lemma move_count_at (hne : x ≠ y) {σ : Fin 2} {X : Occupation d L}
    (hx : (x,σ) ∈ X) (hy : (y,σ) ∉ X) :
    (if (({x,y} : SetOfSites d L) ∩ doublons (d := d) X).card = 1 then
      (1:ℂ) else 0) = siteOcc (hopTo (y,σ) (x,σ) X) x := by
  have hny : y ∉ doublons (d := d) X := by
    intro h
    have hc := (Finset.mem_filter.mp h).2
    fin_cases σ
    · exact hy hc.1
    · exact hy hc.2
  have hi : ({x,y} : SetOfSites d L) ∩ doublons (d := d) X =
      if x ∈ doublons (d := d) X then {x} else ∅ := by
    ext z
    by_cases hz : z = y
    · split <;> simp [hz,hny,hne.symm]
    · by_cases hx' : x ∈ doublons (d := d) X <;> simp [hx',hz]
  rw [hi]
  unfold siteOcc
  rw [Fin.sum_univ_two]
  fin_cases σ <;> simp [doublons,hopTo,hne] <;> split_ifs <;> simp_all

theorem move_count (hne : x ≠ y) (ψ : Vec d L) :
    localDoublonProj (d := d) {x,y} 1 (move (d := d) x y ψ) =
      move (d := d) x y (siteNumber x ψ) := by
  rw [move,LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ext X
  have hne' : (x,σ) ≠ (y,σ) := by simp [hne]
  rw [localDoublonProj_apply,create_annihilate_apply hne',create_annihilate_apply hne']
  by_cases h : (x,σ) ∈ X ∧ (y,σ) ∉ X
  · rw [ite_eq_left h,ite_eq_left h,siteNumber_apply,← move_count_at hne h.1 h.2]
    split <;> simp
  · simp [h]

lemma projected_plus (S : SetOfSites d L) (hS : S.Nonempty)
    (hp : ψ ∈ projectedSpace (V d L)) :
    plus S ψ = localDoublonProj (d := d) S 1 (hops S ψ) := by
  rw [plus,LinearMap.sum_apply,Finset.sum_eq_single 0]
  · simp [Module.End.mul_apply,projection_count S 0 hp]
  · intro k _ hk
    rw [Module.End.mul_apply,projection_count S k hp,ite_eq_right hk,map_zero]
  · exact fun h => (h (Finset.mem_range.mpr (Finset.card_pos.mpr hS))).elim

lemma pair_hops (ha : (torusGraph d.toNat L).Adj x y) :
    hops (d := d) {x,y} = -(move (d := d) x y + move (d := d) y x) := by
  have hne := ha.ne
  rw [hops,move,move]
  have swap : ({y,x} : SetOfSites d L) = {x,y} := Finset.pair_comm _ _
  simp only [Finset.sum_insert (by simp [hne] : x ∉ ({y} : SetOfSites d L)),
    Finset.sum_singleton,ha,ha.symm,SimpleGraph.irrefl,false_and,swap,true_and,ite_false,ite_true,
    zero_add,add_zero,Finset.sum_add_distrib]
  push_cast
  module

end BeforeCut

end FixedU
