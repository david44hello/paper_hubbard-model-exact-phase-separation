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

lemma number_projected (x : V d L) (hp : ψ ∈ projectedSpace (V d L)) :
    siteNumber x ψ ∈ projectedSpace (V d L) := by
  intro X hx
  rw [siteNumber_apply,hp _ hx,mul_zero]

lemma number_comm (x y : V d L) (ψ : Vec d L) :
    siteNumber x (siteNumber y ψ) = siteNumber y (siteNumber x ψ) := by
  ext X
  simp only [siteNumber_apply,mul_left_comm]

lemma single_eq (x : V d L) (hp : ψ ∈ projectedSpace (V d L)) :
    singleOp x ψ = siteNumber x ψ := by
  ext X
  rw [singleOp_apply,siteNumber_apply]
  by_cases h : NoDouble X
  · have hx := h x
    unfold siteOcc
    rw [Fin.sum_univ_two]
    split_ifs <;> norm_num
    tauto
  · simp [hp _ h]

lemma annihilate_number (x : V d L) (σ : Fin 2) (hp : ψ ∈ projectedSpace (V d L)) :
    annihilate (x,σ) (siteNumber x ψ) = annihilate (x,σ) ψ := by
  ext X
  rw [annihilate_apply,annihilate_apply]
  split
  · rfl
  rw [siteNumber_apply]
  let S := insert (x,σ) X
  by_cases h : NoDouble S
  · have hx := h x
    have ho : (x,σ) ∈ S := Finset.mem_insert_self _ _
    have he : siteOcc S x = 1 := by
      unfold siteOcc
      rw [Fin.sum_univ_two]
      fin_cases σ <;> split_ifs <;> norm_num at * <;> tauto
    rw [he,one_mul]
  · rw [hp S h,mul_zero]

lemma exchange_number (hne : x ≠ y) (hp : ψ ∈ projectedSpace (V d L)) :
    exchange (d := d) x y (siteNumber x ψ) = exchange (d := d) x y ψ := by
  rw [exchange_comm hne]
  unfold exchange
  simp only [LinearMap.sum_apply,Module.End.mul_apply,annihilate_number _ _ hp]

theorem directed_return (hne : x ≠ y) (hp : ψ ∈ projectedSpace (V d L)) :
    move (d := d) y x (move (d := d) x y (siteNumber x ψ)) =
      (2:ℂ) • singletOp x y ψ := by
  rw [← Module.End.mul_apply,there_back hne.symm,LinearMap.sub_apply,exchange_comm hne.symm,
    exchange_number hne hp,number_comm y x,singletOp,spin_dot]
  change _ = (2:ℂ) • (((1/4:ℂ) • (singleOp x * singleOp y) -
    ((1/2:ℂ) • exchange (d := d) x y - (1/4:ℂ) • (siteNumber x * siteNumber y))) ψ)
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,single_eq y hp,
    single_eq x (number_projected y hp)]
  module

end BeforeCut

end FixedU
