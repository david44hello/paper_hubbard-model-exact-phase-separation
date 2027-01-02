-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SequentialRecord
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Restore Join
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    {A : SetOfSites d L} (θ : ℝ) (ψ : Vec d L) (W : Op d L)

lemma channel_expect (y : V d L) :
    expect (channel (d := d) y W) ψ = expect W (Remove.rest (d := d) y ψ) +
      expect W (removeDown y ψ) := by
  rw [channel_eval,Remove.changeAt]
  ring

lemma comm_node {P Q : Op d L} (h : Commute P Q) : P (Q ψ) = Q (P ψ) :=
  LinearMap.congr_fun h.eq _

lemma anti_nodes {P Q E F : Op d L} (he : Commute E (Q*F)) (hf : Commute F P)
    (hp : P*Q = -(Q*P)) :
    (P*E) ((Q*F) ψ) = -((Q*F) ((P*E) ψ)) := by
  have eq : P*E*(Q*F) = -(Q*F*(P*E)) := by
    rw [mul_assoc P,he.eq,← mul_assoc,← mul_assoc P,hp,neg_mul,neg_mul,
      mul_assoc Q P,← hf.eq]
    simp only [mul_assoc]
  exact LinearMap.congr_fun eq ψ

lemma remove_fill (h : x ≠ y) :
    removeDown y (fillUp x ψ) = - fillUp x (removeDown y ψ) := by
  have he := (Remove.outside_double y).fillUp (y := x) (by simpa using h)
  have hf := (Remove.outside_empty x y (by simpa using h.symm) 1).1
  apply anti_nodes ψ he hf
  rw [create_annihilate_anticomm (by simp),neg_neg]

lemma remove_remove (h : x ≠ y) :
    removeDown y (removeDown x ψ) = - removeDown x (removeDown y ψ) := by
  have he := (Remove.outside_double y).removeDown (x := x) (by simpa using h)
  have hf := (Remove.outside_double x y (by simpa using h.symm) 1).1
  exact anti_nodes ψ he hf (annihilate_anticomm (by simp [h.symm]))

lemma rest_node {P : Op d L} (h : Commute (doubleOp y) P) :
    Remove.rest (d := d) y (P ψ) = P (Remove.rest (d := d) y ψ) := by
  rw [Remove.rest,Remove.rest,comm_node ψ h,map_sub]

lemma retain_node {P : Op d L} (h : Commute (defect (d := d) x) P) :
    retain (d := d) x θ (P ψ) = P (retain (d := d) x θ ψ) := by
  rw [retain,retain,comm_node ψ h,map_add,map_smul]

lemma read_other_site (h : x ≠ y) :
    Join.read (d := d) x θ ψ (channel (d := d) y W) =
      Join.read (d := d) x θ (Remove.rest (d := d) y ψ) W +
      Join.read (d := d) x θ (removeDown y ψ) W := by
  have hx : y ∉ ({x} : SetOfSites d L) := by simpa using h.symm
  have hy : x ∉ ({y} : SetOfSites d L) := by simpa using h
  have h₀ : OutsideCommute {x} (defect (d := d) x) :=
    (Remove.outside_empty x).add (Remove.outside_double x)
  have h₁ := retain_node θ ψ ((Commute.one_right _).sub_right (h₀.doubleOp hx))
  change retain (d := d) x θ (Remove.rest (d := d) y ψ) =
    Remove.rest (d := d) y (retain (d := d) x θ ψ) at h₁
  have hn (v : Vec d L) : expect W (-v) = expect W v := by simp [expect]
  rw [expand,expand,expand,channel_expect,channel_expect,channel_expect,
    h₁,retain_node θ ψ (h₀.removeDown hx),rest_node ψ ((Remove.outside_double y).fillUp hy),
    rest_node ψ ((Remove.outside_double y).removeDown hy),remove_fill ψ h,remove_remove ψ h,hn,hn]
  ring

end ExactHubbard.Coherent
