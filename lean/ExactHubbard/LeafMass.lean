-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Draw
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
variable (U b c₅ : ℝ) (X : Occupation d L)

def matching (s : G.Record) (i : Fin (G.k+1)) (x : V d L) (m : Mark) :=
  if x ∈ G.centers i ∧ s i x ≠ .none then
    if s i x = m then G.coin U b c₅ X i x m else 0
  else G.coin U b c₅ X i x m

lemma matching_nn (s : G.Record) (i : Fin (G.k+1)) (x : V d L) (m : Mark) :
    0 ≤ G.matching U b c₅ X s i x m := by
  unfold matching
  split_ifs <;> first | exact le_rfl | exact G.coin_nonneg _ _ _ _ _ _ _

def matchedMass (s ω : G.Record) :=
  ∏ i, ∏ x, G.matching U b c₅ X s i x (ω i x)

lemma total_below (ω : G.Record) : G.mass U b c₅ X ω ≤
    ∑ s ∈ G.leaves, G.matchedMass U b c₅ X s ω := by
  have hpos (s : G.Record) (_ : s ∈ G.leaves) : 0 ≤ G.matchedMass U b c₅ X s ω :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => G.matching_nn _ _ _ _ s i x _
  by_cases hz : G.mass U b c₅ X ω = 0
  · rw [hz]
    exact Finset.sum_nonneg hpos
  obtain ⟨s,hs,hc⟩ := G.positive_completion U b c₅ X hz
  apply le_trans _ (Finset.single_le_sum hpos hs)
  apply le_of_eq
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
  unfold matching
  split
  · rename_i h
    rw [ite_eq_left (hc i x h.2)]
  · rfl

lemma match_le (s : G.Record) (i : Fin (G.k+1)) (x : V d L) :
    (∑ m, G.matching U b c₅ X s i x m) ≤
      if x ∈ G.centers i then G.readWeight U b c₅ i (s i x) (G.u U X i x) ^ 2 else 1 := by
  by_cases hx : x ∈ G.centers i
  · rw [ite_eq_left hx]
    by_cases hn : s i x = .none
    · simp only [matching,hn,ne_eq,not_true_eq_false,and_false,ite_false,coin_total,
        readWeight,one_pow]
      exact le_rfl
    · simp only [matching,ite_eq_left (And.intro hx hn),Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,coin,ite_eq_left hx]
      split <;> first | exact le_rfl | exact sq_nonneg _
  · simp [matching,hx,coin_total]

lemma sum_matching (s : G.Record) : (∑ ω, G.matchedMass U b c₅ X s ω) ≤
    G.amplitude U b c₅ s X ^ 2 := by
  unfold matchedMass amplitude
  rw [← Fintype.prod_sum (fun i (f : V d L → Mark) => ∏ x, G.matching U b c₅ X s i x (f x)),
    ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun f _ =>
    Finset.prod_nonneg fun x _ => G.matching_nn _ _ _ _ s i x _) ?_
  intro i _
  rw [← Fintype.prod_sum, ← Finset.prod_pow]
  refine le_trans (Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun m _ =>
    G.matching_nn U b c₅ X s i x m) (fun x _ => G.match_le U b c₅ X s i x)) ?_
  rw [← Finset.prod_filter]
  simp

/-- Full assignments have total mass one. Each reaches at least one
terminal record. The unexamined choices sum out independently. -/
theorem amplitude_cover : 1 ≤ ∑ s ∈ G.leaves, G.amplitude U b c₅ s X ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun ω _ => G.total_below U b c₅ X ω
  rw [mass_total, Finset.sum_comm] at h
  exact h.trans (Finset.sum_le_sum fun s _ => G.sum_matching U b c₅ X s)

end Layout

end ExactHubbard
