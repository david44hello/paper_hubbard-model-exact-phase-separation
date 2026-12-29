-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProjectorLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L} {X Y : Op d L}
    {A B : Family d L} {z w : ℂ}

def Grade (z : ℂ) (X : Op d L) := D d L * X - X * D d L = z • X

lemma local_change_D (h : OutsideCommute S X) :
    D d L * X - X * D d L = localDoublons S * X - X * localDoublons S := by
  have hh : Commute X (∑ y ∈ Sᶜ, doubleOp y) :=
    Commute.sum_right _ _ _ (fun _ hy => h.doubleOp (Finset.mem_compl.mp hy))
  unfold D localDoublons
  rw [← Finset.sum_add_sum_compl S,add_mul,mul_add,hh.eq]
  abel

lemma proj_value (S : SetOfSites d L) (i : ℕ) :
    localDoublons S * localDoublonProj (d := d) S i =
      (i:ℂ) • localDoublonProj (d := d) S i ∧
    localDoublonProj (d := d) S i * localDoublons S =
      (i:ℂ) • localDoublonProj (d := d) S i := by
  constructor <;> apply LinearMap.ext <;> intro ψ <;> ext Y <;>
    simp only [Module.End.mul_apply,localDoublonProj_apply,localDoublons_apply,
      LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul] <;> split <;> simp_all

lemma Grade.zero (z : ℂ) : Grade (d := d) (L := L) z 0 := by simp [Grade]

lemma Grade.sub (h : Grade z X) (k : Grade z Y) : Grade z (X-Y) := by
  unfold Grade at *
  rw [mul_sub,sub_mul,smul_sub,← h,← k]
  abel

lemma Grade.mul (h : Grade z X) (k : Grade w Y) : Grade (z+w) (X*Y) := by
  unfold Grade at *
  rw [add_smul,← smul_mul_assoc,← mul_smul_comm w,← h,← k,sub_mul,mul_sub]
  simp only [mul_assoc]
  abel

lemma Grade.scale (h : Grade z X) (t : ℂ) : Grade z (t • X) := by
  unfold Grade at *
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,h,smul_comm]

lemma Grade.sum {ι : Type} (s : Finset ι) (f : ι → Op d L) (h : ∀ i ∈ s, Grade z (f i)) :
    Grade z (∑ i ∈ s, f i) := by
  unfold Grade
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl h

lemma Grade.bracket (ha : ∀ S, Grade z (A S)) (hb : ∀ S, Grade w (B S))
    (S : SetOfSites d L) : Grade (z+w) (bracket A B S) := by
  refine Grade.sum _ _ fun T _ => Grade.sum _ _ fun F _ => ?_
  split
  · refine ((ha T).mul (hb F)).sub ?_
    rw [add_comm]
    exact (hb F).mul (ha T)
  · exact Grade.zero _

lemma Grade.block (h : OutsideCommute S X) (i j : ℕ) :
    Grade ((i:ℂ)-(j:ℂ)) (localDoublonProj S i * X * localDoublonProj S j) := by
  have hh := ((outsideCommute_localDoublonProj S i).mul h).mul (outsideCommute_localDoublonProj S j)
  rw [Grade,local_change_D hh,← mul_assoc,← mul_assoc,(proj_value S i).1,
    mul_assoc (localDoublonProj S i * X), (proj_value S j).2,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,sub_smul]

lemma Grade.pinch_block (h : Grade z X) (hx : OutsideCommute S X)
    (hz : z ≠ 0) (i : ℕ) :
    localDoublonProj S i * X * localDoublonProj S i = 0 := by
  let P := localDoublonProj (d := d) S i
  have ht := congrArg (fun t => P * t * P) (show _ = z • X from h)
  change P * (D d L * X - X * D d L) * P = P * (z • X) * P at ht
  rw [local_change_D hx,mul_sub,← mul_assoc P (localDoublons S),sub_mul,
    ← mul_assoc P X (localDoublons S),mul_assoc (P*X)] at ht
  unfold P at ht
  rw [(proj_value S i).2,(proj_value S i).1,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,sub_self] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left hz

lemma Grade.off (h : Grade z X) (hx : OutsideCommute S X) (hz : z ≠ 0) :
    pinchDoublons S X = 0 :=
  Finset.sum_eq_zero fun i _ => h.pinch_block hx hz i

end BeforeCut

end FixedU
