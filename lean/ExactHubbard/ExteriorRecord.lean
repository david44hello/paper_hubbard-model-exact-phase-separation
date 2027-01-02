-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PartialMean
public import ExactHubbard.RecordedCost
public import ExactHubbard.LowProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {A S : SetOfSites d L} {x : V d L}

lemma recorded_mean {f : Ensemble d L} {n : ℕ} {r : Recorded d L n} (h : f.RecordedBy r)
    (W : Op d L) :
    ∑ i, expect W (r.ψ i) =
      ∑ i, ∑ D, expect W (Ensemble.eraseBranch (d := d) (f.v i) D) := by
  obtain ⟨e,he⟩ := h
  simp_rw [he]
  exact (e.sum_comp (fun p => expect W (Ensemble.eraseBranch (d := d) (f.v p.1) p.2))).trans
    (Fintype.sum_prod_type _)

lemma partial_ensemble (A : SetOfSites d L) (f : Ensemble d L) :
    ∃ F : Ensemble d L, ∀ W : Op d L, F.avg W = ∑ i, mean (d := d) A (f.v i) W := by
  let I := Fin f.n × ↥A.powerset
  let v (p : I) := erase (d := d) A p.2.val (f.v p.1)
  have he : ∑ p, ‖v p‖^2 = 1 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) f.unit
    exact (Finset.sum_attach A.powerset (fun D => ‖erase (d := d) A D (f.v i)‖^2)).trans
      (norm_sum _ _)
  refine ⟨Leaf.ensembleOfFamily v he,?_⟩
  intro W
  rw [Leaf.ensembleOfFamily_avg,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_attach A.powerset
    (fun D => expect W (erase (d := d) A D (f.v i)))

def projectedEnsemble {n : ℕ} (r : Recorded d L n) : Ensemble d L :=
  ⟨n,r.ψ,r.unit⟩

/-- Section 7, Step 1. The interior state is preserved for all
number-preserving local operators, including changes in doublon count.
The exterior state is exactly the recorded projection there. -/
theorem exterior_record (I : SetOfSites d L) {f : Ensemble d L}
    {n : ℕ} {r : Recorded d L n} (h : f.RecordedBy r) :
    ∃ F : Ensemble d L, Join.Same I F f ∧ Join.Same Iᶜ F (projectedEnsemble r) := by
  obtain ⟨F,hF⟩ := partial_ensemble Iᶜ f
  refine ⟨F,?_,?_⟩
  · intro S hs W hW
    rw [hF]
    have hd : Disjoint Iᶜ S := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.mem_compl.mp hx (hs hy))
    exact Finset.sum_congr rfl fun _ _ => mean_outside _ hW.outside hd
  · intro S hs W hW
    rw [hF]
    change _ = ∑ i, expect W (r.ψ i)
    rw [recorded_mean h]
    exact Finset.sum_congr rfl fun _ _ => mean_inside _ hW.outside hs

variable {f : Ensemble d L} {n : ℕ} {r : Recorded d L n}

lemma vacancy_eq (h : f.RecordedBy r) (x : V d L) :
    (projectedEnsemble r).avg (emptyOp x) = f.avg (emptyOp x) := by
  change (∑ i, expect (emptyOp x) (r.ψ i)) = _
  rw [recorded_mean h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mean_inside _ (Remove.outside_empty x) (Finset.Subset.refl _),vacancies]

lemma bond_ensemble (h : f.RecordedBy r) {U : ℝ} (hu : 4 ≤ U) (x y : V d L) :
    (projectedEnsemble r).avg (bondEnergy U x y) ≤
      f.avg (bondEnergy U x y) + 136 * (f.avg (doubleOp x) + f.avg (doubleOp y)) := by
  change (∑ i, expect (bondEnergy (d := d) U x y) (r.ψ i)) ≤ _
  rw [recorded_mean h]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => bond_cost hu x y (f.v i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hc
  exact hc

end ExactHubbard.Restore
