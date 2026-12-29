-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LeafMass
public import ExactHubbard.Origins
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- The priority of R2 over R3, the highest-level rule in R3 and
the injective order determine the next block uniquely. -/
lemma next_unique {s : G.Record} {i j : ℕ} {a y : V d L}
    (hi : G.next s i a) (hj : G.next s j y) : (i,a) = (j,y) := by
  apply G.ordered
  rcases hi with ⟨ha,hmin⟩ | ⟨hno,ha,hmax⟩
  · rcases hj with ⟨hy,hmin'⟩ | ⟨hno',_,_⟩
    · exact le_antisymm (hmin j y hy) (hmin' i a ha)
    · exact (hno' i a ha).elim
  · rcases hj with ⟨hy,_⟩ | ⟨_,hy,hmax'⟩
    · exact (hno j y hy).elim
    · have h₁ := hmax j y hy
      have h₂ := hmax' i a ha
      omega

/-- A completed array determines the entire batch of sibling labels. -/
lemma assign_unique {r s t ω : G.Record} {j : ℕ} {A : SetOfSites d L}
    (hs : G.assign r s j A) (ht : G.assign r t j A)
    (cs : G.conforms s ω) (ct : G.conforms t ω) : s = t := by
  funext i x
  have h := hs i x
  have h' := ht i x
  by_cases hx : i.val = j ∧ x ∈ A
  · rw [ite_eq_left hx] at h h'
    exact (cs i x (admissible_present h.2)).trans
      (ct i x (admissible_present h'.2)).symm
  · rw [ite_eq_right hx] at h h'
    exact h.trans h'.symm

lemma advance_unique {r s t ω : G.Record}
    (hs : G.advance r s) (ht : G.advance r t)
    (cs : G.conforms s ω) (ct : G.conforms t ω) : s = t := by
  obtain ⟨i,a,hi,ha⟩ := hs
  obtain ⟨j,y,hj,hy⟩ := ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (G.next_unique hi hj)
  exact G.assign_unique ha hy cs ct

lemma conforms_before {r s ω : G.Record}
    (h : Relation.ReflTransGen G.advance r s) (cs : G.conforms s ω) :
    G.conforms r ω := by
  intro i x hx
  have he := G.kept h i x hx
  exact he.trans (cs i x (by rwa [← he]))

lemma first_advance {r s : G.Record} (h : Relation.ReflTransGen G.advance r s) :
    r = s ∨ ∃ t, G.advance r t ∧ Relation.ReflTransGen G.advance t s := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u s _ hu ih =>
    rcases ih with rfl | ⟨t,ht,htu⟩
    · exact Or.inr ⟨_,hu,.refl⟩
    · exact Or.inr ⟨t,ht,htu.tail hu⟩

/-- Every path conforming to the array is an initial part of any
terminal path from the same record conforming to that array. -/
lemma path_to_leaf {r s t ω : G.Record}
    (hs : Relation.ReflTransGen G.advance r s)
    (ht : Relation.ReflTransGen G.advance r t)
    (hleaf : t ∈ G.leaves) (cs : G.conforms s ω) (ct : G.conforms t ω) :
    Relation.ReflTransGen G.advance s t := by
  revert cs
  induction hs with
  | refl => exact fun _ => ht
  | @tail u s _ hu ih =>
    intro cs
    have hus : Relation.ReflTransGen G.advance u s := .tail .refl hu
    have hprev := ih (G.conforms_before hus cs)
    rcases G.first_advance hprev with he | ⟨v,hv,hvt⟩
    · subst u
      obtain ⟨i,a,hn,_⟩ := hu
      exact ((Finset.mem_filter.mp hleaf).2.2 i a hn).elim
    · have he := G.advance_unique hu hv cs (G.conforms_before hvt ct)
      subst v
      exact hvt

/-- At most one terminal record conforms to a given completed array. -/
lemma leaf_unique {s t ω : G.Record} (hs : s ∈ G.leaves) (ht : t ∈ G.leaves)
    (cs : G.conforms s ω) (ct : G.conforms t ω) : s = t := by
  obtain ⟨r,hr,hrs⟩ := G.leaf_reached hs
  obtain ⟨q,hq,hqt⟩ := G.leaf_reached ht
  have he := G.assign_unique hr hq (G.conforms_before hrs cs) (G.conforms_before hqt ct)
  subst q
  have hst := G.path_to_leaf hrs hqt ht cs ct
  rcases G.first_advance hst with he | ⟨u,⟨i,a,hn,_⟩,_⟩
  · exact he
  · exact ((Finset.mem_filter.mp hs).2.2 i a hn).elim

/-- Every assigned entry of a reached record is an admissible mark
at a center of its own level. -/
lemma read_valid {s : G.Record} (hs : G.reached s)
    (i : Fin (G.k+1)) (x : V d L) (hx : s i x ≠ .none) :
    x ∈ G.centers i ∧ admissibleMark i (s i x) := by
  obtain ⟨r,hr,h⟩ := hs
  revert hx
  induction h with
  | refl =>
    intro hx
    have ha := hr i x
    split at ha
    · rename_i hm
      rw [hm.1]
      exact ⟨hm.2,ha.2⟩
    · exact (hx ha).elim
  | @tail u s _ he ih =>
    intro hx
    obtain ⟨j,a,_,ha⟩ := he
    have hb := ha i x
    split at hb
    · rename_i hm
      rw [hm.1]
      exact ⟨(Finset.mem_inter.mp hm.2).1,hb.2⟩
    · rw [hb] at hx ⊢
      exact ih hx

section
variable (U b c₅ : ℝ) (X : Occupation d L)

/-- For a leaf, matching restricts the product measure exactly to
the completed arrays conforming to the record. -/
lemma matchedMass_eq {s : G.Record} (hs : s ∈ G.leaves) (ω : G.Record) :
    G.matchedMass U b c₅ X s ω =
      if G.conforms s ω then G.mass U b c₅ X ω else 0 := by
  by_cases hc : G.conforms s ω
  · rw [ite_eq_left hc]
    unfold matchedMass mass
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
    unfold matching
    split
    · rename_i h
      rw [ite_eq_left (hc i x h.2)]
    · rfl
  · rw [ite_eq_right hc]
    unfold conforms at hc
    push Not at hc
    obtain ⟨i,x,hp,hne⟩ := hc
    have hx := (G.read_valid (G.leaf_reached hs) i x hp).1
    unfold matchedMass
    refine Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
    rw [matching,ite_eq_left (And.intro hx hp),ite_eq_right hne]

/-- Each completed array contributes its mass to exactly one leaf
whenever its mass is nonzero. -/
lemma total_matching (ω : G.Record) :
    (∑ s ∈ G.leaves, G.matchedMass U b c₅ X s ω) = G.mass U b c₅ X ω := by
  by_cases hz : G.mass U b c₅ X ω = 0
  · rw [hz]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [G.matchedMass_eq U b c₅ X hs ω,hz,ite_self]
  obtain ⟨s,hs,hc⟩ := G.positive_completion U b c₅ X hz
  rw [Finset.sum_eq_single_of_mem s hs]
  · rw [G.matchedMass_eq U b c₅ X hs ω,ite_eq_left hc]
  · intro t ht hne
    rw [G.matchedMass_eq U b c₅ X ht ω]
    exact ite_eq_right fun h => hne (G.leaf_unique ht hs h hc)

lemma match_eq {s : G.Record} (hs : s ∈ G.leaves)
    (i : Fin (G.k+1)) (x : V d L) :
    (∑ m, G.matching U b c₅ X s i x m) =
      if x ∈ G.centers i then G.readWeight U b c₅ i (s i x) (G.u U X i x) ^ 2 else 1 := by
  by_cases hx : x ∈ G.centers i
  · rw [ite_eq_left hx]
    by_cases hn : s i x = .none
    · simp only [matching,hn,ne_eq,not_true_eq_false,and_false,ite_false,coin_total,
        readWeight,one_pow]
    · have hm := (G.read_valid (G.leaf_reached hs) i x hn).2
      simp only [matching,ite_eq_left (And.intro hx hn),Finset.sum_ite_eq,Finset.mem_univ,
        ite_true]
      rw [coin,ite_eq_left hx,ite_eq_left hm]
  · simp [matching,hx,coin_total]

/-- Summing out the independent choices at unread coordinates gives
the squared amplitude of the leaf. -/
lemma sum_matching_eq {s : G.Record} (hs : s ∈ G.leaves) :
    (∑ ω, G.matchedMass U b c₅ X s ω) = G.amplitude U b c₅ s X ^ 2 := by
  unfold matchedMass amplitude
  rw [← Fintype.prod_sum (fun i (f : V d L → Mark) => ∏ x, G.matching U b c₅ X s i x (f x)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fintype.prod_sum,← Finset.prod_pow]
  simp_rw [G.match_eq U b c₅ X hs i]
  rw [← Finset.prod_filter]
  simp

end

/-- The squared amplitudes of all terminal records sum to one for
every occupation and every layout. -/
theorem amplitude_total (U b c₅ : ℝ) (X : Occupation d L) :
    (∑ s ∈ G.leaves, G.amplitude U b c₅ s X ^ 2) = 1 := by
  calc
    _ = ∑ s ∈ G.leaves, ∑ ω, G.matchedMass U b c₅ X s ω :=
      Finset.sum_congr rfl fun s hs => (G.sum_matching_eq U b c₅ X hs).symm
    _ = ∑ ω, G.mass U b c₅ X ω := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => G.total_matching U b c₅ X ω
    _ = 1 := G.mass_total U b c₅ X

end Layout

end ExactHubbard
