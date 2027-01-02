-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Dressing
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S T : SetOfSites d L}
    {A B : Family d L} {X : Op d L}

lemma larger_local (hs : S ⊆ T) (h : OutsideCommute S X) (he : Commute X (localElectrons S)) :
    OutsideCommute T X ∧ Commute X (localElectrons T) := by
  refine ⟨fun x hx => h x (fun hS => hx (hs hS)),?_⟩
  unfold localElectrons
  rw [← Finset.sum_sdiff hs]
  exact (Commute.sum_right _ _ _ fun x hx => h.siteNumber (Finset.mem_sdiff.mp hx).2).add_right he

lemma Local.diff (ha : Local A) (hb : Local B) : Local (A-B) := by
  intro S
  refine ⟨?_,(ha S).2.1.sub (hb S).2.1,(ha S).2.2.sub_left (hb S).2.2⟩
  intro hn
  by_cases h : A S = 0
  · exact (hb S).1 fun h' => hn (by simp [h,h'])
  · exact (ha S).1 h

lemma Local.scale (ha : Local A) (z : ℂ) : Local (z • A) := by
  intro S
  exact ⟨fun hn => (ha S).1 fun hz => hn (by simp [hz]),
    (ha S).2.1.smul _,(ha S).2.2.smul_left z⟩

lemma Local.bracket (ha : Local A) (hb : Local B) : Local (bracket A B) := by
  intro S
  let f := fun T F : SetOfSites d L =>
    if T ∪ F = S ∧ (T ∩ F).Nonempty then A T * B F - B F * A T else 0
  have hs (T F : SetOfSites d L) :
      OutsideCommute S (f T F) ∧ Commute (f T F) (localElectrons S) := by
    unfold f
    split
    · rename_i hh
      obtain ⟨ho,he⟩ := larger_local (show T ⊆ S by rw [← hh.1];exact Finset.subset_union_left)
        (ha T).2.1 (ha T).2.2
      obtain ⟨ho',he'⟩ := larger_local (show F ⊆ S by rw [← hh.1];exact Finset.subset_union_right)
        (hb F).2.1 (hb F).2.2
      exact ⟨(ho.mul ho').sub (ho'.mul ho),(he.mul_left he').sub_left (he'.mul_left he)⟩
    · exact ⟨.zero _,Commute.zero_left _⟩
  refine ⟨?_,outsideCommute_sum _ _ S (fun T _ => outsideCommute_sum _ _ S (fun F _ => (hs T F).1)),
    Commute.sum_left _ _ _ (fun T _ => Commute.sum_left _ _ _ (fun F _ => (hs T F).2))⟩
  intro hn
  by_contra hc
  apply hn
  refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun F _ => ?_
  split
  · rename_i ht
    by_cases hT : A T = 0
    · simp [hT]
    by_cases hF : B F = 0
    · simp [hF]
    obtain ⟨x,hx⟩ := ht.2
    exfalso
    apply hc
    rw [← ht.1,Finset.coe_union]
    exact SimpleGraph.induce_union_connected ((ha T).1 hT).preconnected
      ((hb F).1 hF).preconnected ⟨x,Finset.mem_inter.mp hx⟩
  · rfl

lemma Local.power (ha : Local A) (hb : Local B) (k : ℕ) : Local (adPower A B k) := by
  induction k with
  | zero => exact hb
  | succ k ih => exact ha.bracket ih

def centralizer (X : Op d L) : Submodule ℂ (Vec d L →L[ℂ] Vec d L) where
  carrier := {T | Commute T.toLinearMap X}
  zero_mem' := Commute.zero_left _
  add_mem' := fun ha hb => Commute.add_left ha hb
  smul_mem' := fun c _ h => Commute.smul_left h c

lemma limit_comm {f : ℕ → Op d L} {Y : Op d L} (hf : ∀ i, Commute (f i) Y)
    (hs : HasSum (fun i => LinearMap.toContinuousLinearMap (f i))
      (LinearMap.toContinuousLinearMap X)) : Commute X Y := by
  let P := centralizer (d := d) Y
  have hc : IsClosed (P : Set (Vec d L →L[ℂ] Vec d L)) := P.closed_of_finiteDimensional
  exact hc.mem_of_tendsto hs (Eventually.of_forall fun T =>
    P.sum_mem (fun i _ => show LinearMap.toContinuousLinearMap (f i) ∈ P from hf i))

lemma SumsTo.locality {F : ℕ → Family d L} (hs : SumsTo F A) (h : ∀ i, Local (F i)) : Local A := by
  intro S
  refine ⟨?_,fun x hx σ => ⟨limit_comm (fun i => ((h i S).2.1 x hx σ).1) (hs S),
    limit_comm (fun i => ((h i S).2.1 x hx σ).2) (hs S)⟩,
    limit_comm (fun i => (h i S).2.2) (hs S)⟩
  intro hn
  by_contra hc
  have hz (i : ℕ) : F i S = 0 := by
    by_contra h'
    exact hc ((h i S).1 h')
  have he := (hs S).unique (show HasSum (fun k => LinearMap.toContinuousLinearMap (F k S)) 0
    from by simp [hz])
  exact hn (LinearMap.toContinuousLinearMap.injective (he.trans (map_zero _).symm))

end BeforeCut

end FixedU
