-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GainCriterion
public import WeakExchange.AbsorbRadii
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb
variable {L : ℕ} [NeZero L] (G : Layout d L) {ψ : Vec d L}

def marker (d : Dim) (L : ℕ) : Wave d L :=
  fun η => if η = (fun _ => none) then 1 else 0

lemma marker_unit (d : Dim) (L : ℕ) [NeZero L] : nsq (marker d L) = 1 := by
  simp [nsq,marker,apply_ite]

def transitions (s : G.Record) (a : V d L) :=
  (G.centers 0).filter fun z =>
    (G.phase s .full a).rich ∧ (G.phase s .full z).sparse ∧ torusMaxDist a z ≤ G.q

lemma marker_value (s : G.Record) (J : ℝ) :
    G.grid.payment J (G.phase s .full) (marker d L) =
      ∑ a ∈ G.centers 0, ((G.transitions s a).card : ℝ) := by
  have hn (x) : ¬ (G.phase s .full x).mixed := by
    unfold phase Kind.mixed; split <;> simp
  have hh (x) : G.phase s .full x ≠ .occupied := by
    unfold phase; split <;> simp
  simp only [Grid.payment,marker,apply_ite,norm_one,norm_zero,ite_pow,one_pow,
    zero_pow two_ne_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [Grid.pay,hn,hh,ite_false,Finset.sum_const_zero,zero_add,Finset.filter_false,
    Finset.card_empty,Nat.cast_zero,zero_div,add_zero,transitions,G.centers_zero,Finset.sum_boole]

lemma transitions_card (s : G.Record) {a : V d L} (ha : a ∈ G.centers 0) :
    (G.transitions s a).card ≤ 3^d.toNat := by
  rw [G.centers_zero] at ha
  have hsub : G.transitions s a ⊆ neighborhood d G.q 1 a := by
    intro z hz
    obtain ⟨hc,_,_,hd⟩ := Finset.mem_filter.mp hz
    rw [G.centers_zero] at hc
    apply (mem_neighborhood_iff G.grid.positive G.grid.divides ha hc).mpr
    rwa [torusMaxDist_comm,one_mul]
  exact (Finset.card_le_card hsub).trans (neighborhood_card (q := G.q) (r := 1) a)

lemma transitions_away (s : G.Record) {a : V d L} (ha : a ∈ G.centers 0)
    (hc : a ∉ G.collar s 1) : G.transitions s a = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz,hf,hs,hd⟩ := Finset.mem_filter.mp hz
  have he := G.same_kind_away ha hz hc (by rwa [torusMaxDist_comm,one_mul])
  have hh := he.trans ((G.rich_phase _ _ _).mp hf)
  simp [Kind.sparse,phase,hh] at hs

def gridFactor (d : Dim) := (3:ℝ)^d.toNat * collarFactor d 1

lemma marker_payment (s : G.Record) (U J : ℝ) (hn : ‖ψ‖ = 1) :
    G.grid.payment J (G.phase s .full) (marker d L) ≤
      gridFactor d * G.payment U s ψ := by
  rw [G.marker_value,← Finset.sum_subset (show G.collar s 1 ⊆ G.centers 0 from
    Finset.filter_subset _ _) (fun a ha h => by rw [G.transitions_away s ha h,Nat.cast_eq_zero]; rfl)]
  calc
    _ ≤ ∑ _a ∈ G.collar s 1, (3:ℝ)^d.toNat := by
      exact Finset.sum_le_sum fun _ ha => by exact_mod_cast G.transitions_card s (Finset.mem_filter.mp ha).1
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm,gridFactor,mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.collar_card_price U s le_rfl hn) (by positivity)

end ExactHubbard.Layout
