-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NoPair
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L} {ψ : Vec d L}

def move (x y : V d L) : Op d L := ∑ σ : Fin 2, create (x,σ) * annihilate (y,σ)

def exchange (x y : V d L) : Op d L :=
  ∑ σ : Fin 2, ∑ τ : Fin 2,
    (create (x,σ) * annihilate (x,τ)) * (create (y,τ) * annihilate (y,σ))

lemma car_diag (a : V d L × Fin 2) : (annihilate a * create a : Op d L) =
    1 - create a * annihilate a := by
  apply LinearMap.ext
  intro φ
  ext X
  rw [Module.End.mul_apply,LinearMap.sub_apply,PiLp.sub_apply,Module.End.one_apply,
    annihilate_apply,create_annihilate_self_apply]
  by_cases ha : a ∈ X
  · simp [ha]
  · rw [ite_eq_right ha,ite_eq_right ha,sub_zero,create_apply,ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert ha,← mul_assoc,← Complex.ofReal_mul,jwSign_mul_self]
    simp

lemma car (y : V d L) (σ τ : Fin 2) :
    (annihilate (y,σ) * create (y,τ) : Op d L) =
      (if σ = τ then 1 else 0) - create (y,τ) * annihilate (y,σ) := by
  by_cases h : σ = τ
  · subst τ; rw [car_diag,ite_eq_left rfl]
  · rw [ite_eq_right h,zero_sub,create_annihilate_anticomm (by simp [Ne.symm h]),neg_neg]

lemma across (hne : x ≠ y) (σ τ : Fin 2) :
    (create (x,σ) * annihilate (y,σ) * (create (y,τ) * annihilate (x,τ)) : Op d L) =
      (if σ = τ then create (x,σ) * annihilate (x,σ) else 0) -
        (create (x,σ) * annihilate (x,τ)) * (create (y,τ) * annihilate (y,σ)) := by
  have h := (OutsideCommute.generator (d := d) (a := (y,τ)) (b := (y,σ))
    (S := {y}) (by simp) (by simp) x (by simp [hne]) τ).1.eq
  rw [mul_assoc,← mul_assoc (annihilate (y,σ)),car,sub_mul,mul_sub,h,← mul_assoc]
  by_cases he : σ = τ
  · subst τ; simp [mul_assoc]
  · simp [he,mul_assoc]

theorem there_back (hne : x ≠ y) :
    move (d := d) x y * move (d := d) y x = siteNumber x - exchange (d := d) x y := by
  unfold move exchange siteNumber
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  simp_rw [across hne σ]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq]
  simp

lemma exchange_comm (hne : x ≠ y) :
    exchange (d := d) x y = exchange (d := d) y x := by
  unfold exchange
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  have h := OutsideCommute.generator (d := d) (a := (x,σ)) (b := (x,τ))
    (S := {x}) (by simp) (by simp) y (by simp [hne.symm])
  exact ((h τ).2.mul_right (h σ).1).eq

lemma two_annihilate (hp : ψ ∈ projectedSpace (V d L)) (y : V d L) (σ τ : Fin 2) :
    annihilate (y,σ) (annihilate (y,τ) ψ) = 0 := by
  ext X
  rw [annihilate_apply]
  split
  · rfl
  rw [annihilate_apply]
  split
  · simp
  · rename_i h
    have hne : σ ≠ τ := by rintro rfl; exact h (Finset.mem_insert_self _ _)
    have hd : ¬NoDouble (insert (y,τ) (insert (y,σ) X)) := by
      intro hr
      apply hr y
      fin_cases σ <;> fin_cases τ <;> simp_all
    rw [hp _ hd]
    simp

lemma twice (hne : x ≠ y) (hp : ψ ∈ projectedSpace (V d L)) :
    move (d := d) x y (move (d := d) x y ψ) = 0 := by
  unfold move
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [LinearMap.sum_apply,map_sum]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h : (annihilate (y,σ) * create (x,τ) : Op d L) =
      -(create (x,τ) * annihilate (y,σ)) := by
    rw [create_annihilate_anticomm (by simp [hne]),neg_neg]
  rw [Module.End.mul_apply,Module.End.mul_apply,← Module.End.mul_apply (annihilate (y,σ)),
    h,LinearMap.neg_apply,Module.End.mul_apply,two_annihilate hp,map_zero,neg_zero,map_zero]

end BeforeCut

end FixedU
