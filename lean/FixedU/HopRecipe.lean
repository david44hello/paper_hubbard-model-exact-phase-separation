-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RotationDepth
public import FixedU.InverseRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

def hopShape {d : Dim} (i : Fin d.toNat) : Shape d :=
  ⟨bondSites i, pRawHop i⟩

def hopRecipe (d : Dim) : Recipe d :=
  (List.finRange d.toNat).map (hopShape)

def hopSeries (d : Dim) : Series d
  | 2 => hopRecipe d
  | _ => []

theorem hopSeries_shapes (d : Dim) : Shapes (hopSeries d) := by
  intro n sh hsh
  match n with
  | 0 => simp [hopSeries] at hsh
  | 1 => simp [hopSeries] at hsh
  | 2 =>
    simp only [hopSeries, hopRecipe, List.mem_map] at hsh
    obtain ⟨i, _, rfl⟩ := hsh
    exact bondSites_card_and_connected i
  | n + 3 => simp [hopSeries] at hsh

lemma hops_eq_localTerm (hL : 2 < L) (S : SetOfSites d L) :
    (hops : Family d L) S = localTerm (hopRecipe d) S := by
  have hL1 : 1 < L := by omega
  have hlt : localTerm (hopRecipe d) S =
      ∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pRawHop i) else 0 := by
    unfold localTerm hopRecipe
    rw [List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    simp [hopShape, image_place_bondSites]
  rw [hlt]
  by_cases hex : ∃ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x = S
  · obtain ⟨i₀, x₀, hix₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hix₀, realize_pRawHop, ← hops_pair (torusBond_adj hL1 i₀ x₀), show ({x₀,x₀ + Pi.single i₀ 1} : SetOfSites d L) = S from hix₀]
      · intro x _ hx
        exact ite_eq_right fun h => hx (torusBond_inj hL (h.trans hix₀.symm)).2
      · exact fun h => absurd (Finset.mem_univ x₀) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hi ?_
      exact (torusBond_inj hL (h.trans hix₀.symm)).1
    · exact fun h => absurd (Finset.mem_univ i₀) h
  · have hex' : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S :=
      fun i x h => hex ⟨i, x, h⟩
    have hrhs : (∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pRawHop i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ite_eq_right (hex' i x)
    rw [hrhs,hops_eq_zero_of_not_torusBond hex']

theorem hopSeries_agrees (hL : 2 < L) :
    Agrees (hopSeries d) ((hops : Family d L)) := by
  intro S _
  by_cases h2 : S.card = 2
  · rw [h2]
    exact hops_eq_localTerm hL S
  · have hempty : hopSeries d S.card = [] := by
      rcases (show S.card = 0 ∨ S.card = 1 ∨ 3 ≤ S.card by omega) with h0 | h1 | h3
      · simp [h0, hopSeries]
      · simp [h1, hopSeries]
      · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 3 := ⟨S.card - 3, by omega⟩
        simp [hk, hopSeries]
    rw [hempty, hops_eq_zero_of_not_torusBond (not_torusBond_of_card_ne_two (by omega) h2)]
    simp [localTerm]

theorem hop_recipe (d : Dim) :
    ∃ Q : Series d, Shapes Q ∧
      ∀ L : ℕ, ∀ [NeZero L], 2 < L → Agrees Q ((hops : Family d L)) :=
  ⟨hopSeries d, hopSeries_shapes d, fun _ _ hL => hopSeries_agrees hL⟩


end BeforeCut

end FixedU
