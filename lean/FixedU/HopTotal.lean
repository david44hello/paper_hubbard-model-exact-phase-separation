-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FirstFormula
public import FixedU.BRecPoly
public import FixedU.TwoBonds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

lemma hop_pair_support (S : SetOfSites d L) (hn : hops S ≠ 0) :
    ∃ x y, (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S := by
  by_contra! h
  apply hn
  unfold hops
  suffices (∑ x ∈ S, ∑ y ∈ S, if (torusGraph d.toNat L).Adj x y ∧
      ({x,y} : SetOfSites d L) = S then rawHop x y else 0) = 0 by
    exact (congrArg (fun t : Op d L => (((1/2:ℝ):ℂ)) • t) this).trans (smul_zero _)
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    ite_eq_right fun ha => h x y ha.1 ha.2

lemma hop_family (d : Dim) (L : ℕ) [NeZero L] :
    SupportedFamily (hops : Family d L) := by
  refine fun S => ⟨local_hopping S,?_⟩
  intro hn
  obtain ⟨x,y,ha,rfl⟩ := hop_pair_support S hn
  rw [Finset.coe_insert,Finset.coe_singleton]
  exact SimpleGraph.induce_pair_connected_of_adj ha

lemma pair_at {S : SetOfSites d L} {x : V d L} (hx : x ∈ S) (hn : hops S ≠ 0) :
    ∃ y, (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S := by
  obtain ⟨a,b,ha,rfl⟩ := hop_pair_support S hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,ha,rfl⟩
  · exact ⟨a,ha.symm,Finset.pair_comm _ _⟩

def hopCap (d : Dim) := 2 * d.toReal * (Real.exp 4 * 8)

lemma hops_weight (d : Dim) (L : ℕ) [NeZero L] :
    weight 2 (hops : Family d L) ≤ hopCap d := by
  refine Finset.sup'_le _ _ fun x _ => ?_
  let N := Finset.univ.filter (fun y => (torusGraph d.toNat L).Adj x y)
  let T := N.image (fun y => ({x,y} : SetOfSites d L))
  have hc : (T.card : ℝ) ≤ 2*d.toReal := by
    rw [← dim_cast]
    exact_mod_cast (Finset.card_image_le.trans (torus_degLe d.toNat L x))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ Real.exp 4 * 8 by positivity))
  rw [show (T.card:ℝ) * (Real.exp 4 * 8) =
    ∑ S : SetOfSites d L, if S ∈ T then Real.exp 4 * 8 else 0 by
      rw [← Finset.sum_filter]; simp]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    by_cases he : hops S = 0
    · simp only [he,onorm,map_zero,norm_zero,mul_zero]
      split <;> positivity
    obtain ⟨y,ha,hy⟩ := pair_at hx he
    have ht : S ∈ T := Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,hy⟩
    rw [ite_eq_left ht,← hy,Finset.card_pair ha.ne,show (2:ℝ)*↑(2:ℕ) = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (hopping_bound _) (Real.exp_pos _).le
  · rw [ite_eq_right hx]
    split <;> positivity

lemma hops_univ (S : SetOfSites d L) :
    hops S = (((1/2:ℝ):ℂ)) • ∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then rawHop x y else 0 := by
  let g (x y : V d L) := if (torusGraph d.toNat L).Adj x y ∧
    ({x,y} : SetOfSites d L) = S then rawHop x y else 0
  change (((1/2:ℝ):ℂ)) • ∑ x ∈ S, ∑ y ∈ S, g x y = (((1/2:ℝ):ℂ)) • ∑ x, ∑ y, g x y
  have he (x : V d L) : ∑ y ∈ S, g x y = ∑ y, g x y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    exact fun y _ hy => ite_eq_right fun h => hy (by rw [← h.2]; simp)
  simp_rw [he]
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  exact fun x _ hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun h =>
    hx (by rw [← h.2];simp)

lemma all_hops (d : Dim) (L : ℕ) [NeZero L] :
    total (hops : Family d L) = hoppingOp (torusGraph d.toNat L) := by
  let G := torusGraph d.toNat L
  let b (x y : V d L) : Op d L := ∑ s : Fin 2, create (x,s) * annihilate (y,s)
  have hh (x y : V d L) :
      (∑ S : SetOfSites d L, if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S
        then rawHop x y else 0) =
      -((if G.Adj x y then b x y else 0) + (if G.Adj y x then b y x else 0)) := by
    have hxy := G.adj_comm y x
    unfold G at *
    by_cases ha : (torusGraph d.toNat L).Adj x y <;>
      simp [hxy,ha,rawHop,b,Finset.sum_add_distrib]
  unfold total
  simp_rw [hops_univ]
  rw [← Finset.smul_sum,Finset.sum_comm]
  have he (x : V d L) : (∑ S : SetOfSites d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then rawHop x y else 0) =
      ∑ y : V d L, -((if G.Adj x y then b x y else 0) + (if G.Adj y x then b y x else 0)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => hh x y
  simp_rw [he,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if G.Adj y x then b y x else 0)]
  rw [← two_smul ℂ,smul_neg,smul_smul,show (((1/2:ℝ):ℂ)) * 2 = 1 by push_cast;norm_num,one_smul]
  rfl

end BeforeCut

end FixedU
