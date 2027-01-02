-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExteriorRecord
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join
variable {L n : ℕ} [NeZero L] {U a a₀ μ : ℝ} {r : Recorded d L n} {f : Ensemble d L}
  {A N : SetOfSites d L}

def incident (f : Ensemble d L) (U : ℝ) (A : SetOfSites d L) :=
  ∑ x, ∑ y, if x ∈ A ∨ y ∈ A then link f U x y else 0

lemma adjacent_inside (h : expandTwo (d := d) A ⊆ N)
    {x y : V d L} (hx : x ∈ A) (ha : (torusGraph d.toNat L).Adj x y) :
    x ∈ N ∧ y ∈ N := by
  have hs : twoStep (torusGraph d.toNat L) x ⊆ N :=
    fun _ hz => h (Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)
  exact ⟨hs (Finset.mem_insert_self _ _),
    hs (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using ha)))⟩

def localD (f : Ensemble d L) (N : SetOfSites d L) (x : V d L) :=
  if x ∈ N then f.avg (doubleOp x) else 0

lemma D_nonneg (f : Ensemble d L) (N : SetOfSites d L) (x : V d L) :
    0 ≤ localD f N x := by unfold localD; split <;> [exact avg_double _ _; exact le_rfl]

lemma D_total (f : Ensemble d L) (N : SetOfSites d L) :
    ∑ x, localD f N x = f.avg (localDoublons N) := by
  rw [localDoublons,avg_sum]
  simp only [localD,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem incident_cost (hu : 4 ≤ U) (hl : 3 ≤ L) (h : f.RecordedBy r)
    (hs : expandTwo (d := d) A ⊆ N) :
    incident (projectedEnsemble r) U A ≤ incident f U A +
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) := by
  let t := polaronR d U ^ 2 / 2 * 136
  have ht : 0 ≤ t := by unfold t; positivity
  let w (x : V d L) := t * localD f N x
  have hw (x) : 0 ≤ w x := mul_nonneg ht (D_nonneg f N x)
  have hb := neighbor_both hl Finset.univ w hw
  have he : 4 * (d.toNat:ℝ) * ∑ x, w x =
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) := by
    unfold w
    rw [← Finset.mul_sum,D_total]; unfold t; ring
  rw [he] at hb
  refine le_trans ?_ (add_le_add_right hb _)
  unfold incident
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases ha : (torusGraph d.toNat L).Adj x y
  · rw [ite_eq_left ha]
    by_cases hm : x ∈ A ∨ y ∈ A
    · obtain ⟨hx,hy⟩ := hm.elim (fun hx => adjacent_inside hs hx ha)
        (fun hy => (adjacent_inside hs hy ha.symm).symm)
      simp only [hm,ite_true,link,ha,w,localD,hx,hy,t]
      linarith only [mul_le_mul_of_nonneg_left (bond_ensemble h hu x y)
        (sq_nonneg (polaronR d U))]
    · rw [ite_eq_right hm,ite_eq_right hm,zero_add]
      exact add_nonneg (hw x) (hw y)
  · simp [link,ha]

lemma projected_D (r : Recorded d L n) (x : V d L) :
    (projectedEnsemble r).avg (doubleOp x) = 0 := by
  change (∑ i, expect (doubleOp x) (r.ψ i)) = _
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : doubleOp x (r.ψ i) = 0 := by
    ext X
    rw [double_apply (d := d)]
    split
    · rename_i ht
      exact r.projected i X (fun hn => hn x ht)
    · rfl
  simp [expect,he]

end ExactHubbard.Restore
