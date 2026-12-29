-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NumberPair
public import FixedU.Raising
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L} {ψ : Vec d L}

lemma star_pair (ha : (torusGraph d.toNat L).Adj x y) :
    LinearMap.adjoint (hops (d := d) {x,y}) = hops (d := d) {x,y} := by
  rw [pair_hops ha]
  simp only [move,map_neg,map_add,map_sum,Pin.adjoint_hop,add_comm]

lemma hops_plus (ha : (torusGraph d.toNat L).Adj x y)
    (hp : ψ ∈ projectedSpace (V d L)) :
    hops (d := d) {x,y} (plus (d := d) {x,y} ψ) =
      (2:ℂ) • singletOp x y ψ + (2:ℂ) • singletOp y x ψ := by
  have h1 := move_count (d := d) ha.ne.symm ψ
  rw [Finset.pair_comm y x] at h1
  rw [projected_plus _ (by simp) hp,pair_hops ha]
  simp only [LinearMap.neg_apply,LinearMap.add_apply,map_neg,map_add,
    move_count ha.ne ψ,h1,twice ha.ne (number_projected x hp),
    twice ha.ne.symm (number_projected y hp),directed_return ha.ne hp,
    directed_return ha.ne.symm hp,zero_add,add_comm]
  abel

lemma proj_plus_one (x y : V d L) (k : ℕ) (hp : ψ ∈ projectedSpace (V d L)) :
    localDoublonProj (d := d) {x,y} (k+1) (plus (d := d) {x,y} ψ) =
      if k = 0 then plus (d := d) {x,y} ψ else 0 := by
  rw [projected_plus _ (by simp) hp,← Module.End.mul_apply,localDoublonProj_mul]
  by_cases h : k = 0
  · simp [h]
  · simp [h]

theorem pair_return (ha : (torusGraph d.toNat L).Adj x y)
    (hp : ψ ∈ projectedSpace (V d L)) :
    minus (d := d) {x,y} (plus (d := d) {x,y} ψ) =
      (2:ℂ) • singletOp x y ψ + (2:ℂ) • singletOp y x ψ := by
  rw [minus_eq,LinearMap.sum_apply,Finset.sum_eq_single 0]
  · rw [lowering,Module.End.mul_apply,proj_plus_one x y 0 hp,ite_eq_left rfl,Module.End.mul_apply,
      star_pair ha,hops_plus ha hp,map_add,map_smul,map_smul,
      projection_count _ 0 (singletOp_mem_projectedSpace x y hp),
      projection_count _ 0 (singletOp_mem_projectedSpace y x hp),ite_eq_left rfl,ite_eq_left rfl]
  · intro k _ hk
    rw [lowering,Module.End.mul_apply,proj_plus_one x y k hp,ite_eq_right hk,map_zero]
  · simp

end BeforeCut

end FixedU
