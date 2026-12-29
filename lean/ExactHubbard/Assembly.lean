-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Short
public import ExactHubbard.Long
public import ExactHubbard.ChargeControl
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
namespace Assemble
variable {d : Dim} {L : ℕ} [NeZero L] {U c C κ : ℝ} {n : ℕ}
variable {A B X W : Family d L} {P Q : Series d}

def sumSeries (P Q : Series d) : Series d := fun i => P i ++ Q i

def diffSeries (P Q : Series d) : Series d :=
  sumSeries P (fun i => (Q i).map (scaleShape (-1)))

lemma sum_shapes (hp : Shapes P) (hq : Shapes Q) : Shapes (sumSeries P Q) :=
  fun i sh hs => (List.mem_append.mp hs).elim (hp i sh) (hq i sh)

lemma diff_shapes (hp : Shapes P) (hq : Shapes Q) : Shapes (diffSeries P Q) := by
  apply sum_shapes hp
  intro i sh hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact hq i a ha

lemma sum_agrees (hp : Agrees P A) (hq : Agrees Q B) :
    Agrees (sumSeries P Q) (A+B) := by
  intro S hs
  rw [sumSeries,Pi.add_apply,hp S hs,hq S hs,append_eq]

lemma diff_agrees (hp : Agrees P A) (hq : Agrees Q B) :
    Agrees (diffSeries P Q) (A-B) := by
  intro S hs
  rw [diffSeries,sumSeries,Pi.sub_apply,hp S hs,hq S hs,append_eq,scale_term,
    neg_one_smul,sub_eq_add_neg]

lemma add_herm (ha : Hermitian A) (hb : Hermitian B) : Hermitian (A+B) :=
  fun S => (ha S).add (hb S)

lemma sum_total (A B : Family d L) : total (A+B) = total A + total B := by
  simp [total,Finset.sum_add_distrib]

lemma sub_total (A B : Family d L) : total (A-B) = total A - total B := by
  simp [total,Finset.sum_sub_distrib]

theorem core_total (U : ℝ) :
    total (Pair.core d L U) = ((1:ℂ)/2) •
      ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
        bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y else 0 := by
  have hzero : total (vZeroTerm : Family d L) = ((1:ℂ)/2) •
      ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then bondHopD x y else 0 := by
    unfold total
    simp_rw [vZeroTerm_eq_univ_sum]
    rw [← Finset.smul_sum,Finset.sum_comm]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (torusGraph d.toNat L).Adj x y <;> simp [h]
  have hscale (t : ℂ) (F : Family d L) : total (t • F) = t • total F := by
    simp [total,Finset.smul_sum]
  rw [Pair.core,sub_total,hzero,hscale,singletTerm_total]
  simp only [Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · push_cast
    module
  · simp

def package (P Q R T : Series d) (W : Probe d) (U : ℝ) : Interaction d :=
  ⟨diffSeries R (Pair.coreSeries d U),
    sumSeries (sumSeries (sumSeries (diffSeries P R) Q) T) W.recipe⟩

def remainderTerms (A B X W : Family d L) (U : ℝ) :=
  (A - second d L U + B + X) + W

lemma remainder_agrees {R T : Series d} {W : Probe d}
    (ha : Agrees P A) (hb : Agrees Q B) (hr : Agrees R (second d L U)) (ht : Agrees T X) :
    Agrees (package P Q R T W U).tail (remainderTerms A B X (terms W L) U) :=
  sum_agrees (sum_agrees (sum_agrees (diff_agrees ha hr) hb) ht) (fun _ _ => rfl)

lemma remainder_symm (ha : Hermitian A) (hb : Hermitian B) (hx : Hermitian X)
    (hw : Hermitian W) (U : ℝ) : Hermitian (remainderTerms A B X W U) :=
  add_herm (add_herm (add_herm (ha.diff (second_symm d L U)) hb) hx) hw

theorem exact_identity {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}
    (hd : Dressed Y A B U c C κ n) (Z : Interaction d)
    (hshort : restrict Z.short L = Pair.short d L U)
    (hX : total X = conjugate Y (total W) - total W)
    (hlong : Agrees Z.tail (remainderTerms A B X W U)) :
    conjugate Y (hubbardModelOp (torusGraph d.toNat L) U + total W) - Z.ham U L =
      total (tail (L-1) (remainderTerms A B X W U)) := by
  have hc (V₁ V₂ : Op d L) : conjugate Y (V₁+V₂) = conjugate Y V₁ + conjugate Y V₂ := by
    simp only [conjugate,mul_add,add_mul]
  rw [hc,hd.rotation,Interaction.ham,Interaction.term,hshort,restrict_agrees hlong,
    sum_total,← core_total, Pair.short,sub_total]
  have he := keep_add_tail (L-1) (remainderTerms A B X W U)
  rw [eq_sub_iff_add_eq'.mpr he]
  simp only [remainderTerms,sum_total,sub_total,hX]
  abel

end Assemble

end ExactHubbard
