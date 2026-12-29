-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HeatPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {T : Region d L}
    {U b c₅ : ℝ} {a : V d L} {g : TJConf (V d L) → ℝ} {ψ : Vec d L}
    {P : Recorded d L n} {f : Ensemble d L}

lemma extra_sum (s : G.Record) (f : Ensemble d L) (T : Region d L)
    (ht : T ⊆ corners d L G.q) :
    (∑ a ∈ T, G.extra s f a) ≤ (10:ℝ)^d.toNat * f.avg (localDoublons (G.nearSites s)) := by
  have hmul : (10:ℝ)^d.toNat = 2^d.toNat * 5^d.toNat := by rw [← mul_pow]; norm_num
  simp only [extra,localDoublons,avg_sum,← Finset.mul_sum,hmul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ (a : Sites d L) : (∑ x ∈ Absorb.fiveCube d L G.q a ∩ G.nearSites s, f.avg (doubleOp x)) =
      ∑ x ∈ G.nearSites s, if x ∈ Absorb.fiveCube d L G.q a then f.avg (doubleOp x) else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm]
  simp_rw [h₁]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (avg_double f x)
  have hsub : T.filter (fun a => x ∈ Absorb.fiveCube d L G.q a) ⊆
      neighborhood d G.q 2 (G.foot x) := by
    intro a ha
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp ha
    have hc := ht ha
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    have hyc := neighborhood_subset_corners G.grid.divides hc hy
    have he : G.foot x = y := (cornerOf_eq_iff G.grid.divides x hyc).mpr hxy
    rw [he]
    exact (mem_neighborhood_comm G.grid.positive G.grid.divides hc hyc).mp hy
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (by exact_mod_cast neighborhood_card (d := d) (q := G.q) (r := 2) (G.foot x))

lemma heat_subset {ι : Type} [Fintype ι] (s : G.Record) (r : ℕ) (R C₂ : ℝ)
    (Y : Heat.Family ι d L) :
    Heat.hotZone d L G.q G.M R C₂ (G.phase s .full) Y r ⊆ corners d L G.q := by
  intro x hx
  obtain ⟨Q,hQ,hxQ⟩ := Finset.mem_biUnion.mp hx
  exact neighborhood_subset_corners G.grid.divides (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 hxQ

end ExactHubbard.Layout
