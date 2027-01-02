-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Collar
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s t : G.Record} {i : ℕ} {a : V d L}

def reached (s : G.Record) : Prop :=
  ∃ t, G.assign (fun _ _ => .none) t G.k (G.centers G.k) ∧
    Relation.ReflTransGen G.advance t s

lemma leaf_reached (hs : s ∈ G.leaves) : G.reached s :=
  (Finset.mem_filter.mp hs).2.1

lemma extend_tag (h : G.conforms s t) (hp : G.tag s i a ≠ .none) :
    G.tag t i a = G.tag s i a := by
  unfold tag at hp ⊢
  by_cases hi : i ≤ G.k
  · rw [dite_eq_left hi] at hp
    rw [dite_eq_left hi,dite_eq_left hi]
    exact (h _ _ hp).symm
  · simp [hi]

lemma tag_assign {j : ℕ} {A : SetOfSites d L} (h : G.assign s t j A) (hi : i ≤ G.k) :
    (i = j ∧ a ∈ A ∧ admissibleMark j (G.tag t i a) ∧ G.tag s i a = .none) ∨
    G.tag t i a = G.tag s i a := by
  have hh := h ⟨i,by omega⟩ a
  simp only [tag,dite_eq_left hi] at *
  split at hh
  · rename_i hc; exact Or.inl ⟨hc.1,hc.2,hh.2,hh.1⟩
  · exact Or.inr hh

lemma keeps {j : ℕ} {A : SetOfSites d L} (h : G.assign s t j A) :
    G.conforms s t := by
  intro i x hx
  have hh := h i x
  split at hh
  · exact (hx hh.1).elim
  · exact hh.symm

lemma kept (h : Relation.ReflTransGen G.advance s t) : G.conforms s t := by
  induction h with
  | refl => exact fun _ _ _ => rfl
  | @tail u t _ h ih =>
    obtain ⟨_,_,_,ha⟩ := h
    intro j x hx
    exact (ih j x hx).trans (G.keeps ha j x (by rwa [← ih j x hx]))

lemma event (h : G.next s i a) : G.active s i a :=
  h.elim (fun h => h.1.1) (fun h => h.2.1.1)

def children (i : ℕ) (a : V d L) :=
  (G.centers (i-1)) ∩ cube (G.sideAt i) a

lemma tag_origin (hs : G.reached s) (hi : i ≤ G.k) (h : G.tag s i a ≠ .none) :
    admissibleMark i (G.tag s i a) ∧
    (i = G.k ∨ ∃ t b, G.reached t ∧ G.conforms t s ∧ G.next t (i+1) b ∧
      a ∈ G.children (i+1) b ∧
      ∀ y ∈ G.children (i+1) b, G.tag s i y ≠ .none) := by
  obtain ⟨s₀,h₀,hu⟩ := hs
  induction hu with
  | refl =>
    rcases G.tag_assign (a := a) h₀ hi with ⟨rfl,_,hm,_⟩|hh
    · exact ⟨hm,.inl rfl⟩
    · exact (h (hh.trans (by simp [tag]))).elim
  | @tail t s ht he ih =>
    obtain ⟨j,b,hj,ha⟩ := he
    have hk := G.keeps ha
    rcases G.tag_assign (a := a) ha hi with ⟨hij,hb,hm,_⟩|hh
    · have hjp := (G.event hj).2.1
      have hji : j = i+1 := by omega
      subst j
      refine ⟨hm,.inr ⟨t,b,⟨s₀,h₀,ht⟩,hk,hj,hb,?_⟩⟩
      intro y hy
      have h' := ha ⟨i,by omega⟩ y
      unfold children at hy
      simp only [Nat.add_sub_cancel] at hy h'
      simp only [hy,true_and,ite_true] at h'
      rw [tag,dite_eq_left hi]
      exact admissible_present h'.2
    · rw [hh] at h ⊢
      obtain ⟨hm,hc⟩ := ih h
      refine ⟨hm,?_⟩
      rcases hc with htop|⟨u,b,hr,hc,hn,hy,hy'⟩
      · exact .inl htop
      refine .inr ⟨u,b,hr,?_,hn,hy,?_⟩
      · intro l y hy
        exact (hc l y hy).trans (hk l y (by rwa [← hc l y hy]))
      · intro y hY
        rw [G.extend_tag hk (hy' y hY)]
        exact hy' y hY

lemma opening (hs : G.reached s) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (he : G.expanded s i a) :
    ∃ t, G.reached t ∧ G.conforms t s ∧ G.next t i a ∧
      ∀ y ∈ G.children i a, G.tag s (i-1) y ≠ .none := by
  obtain ⟨hp,y,hy,hc,hm⟩ := he
  obtain ⟨_,htop|⟨t,b,hr,ht,hnext,hb,hall⟩⟩ :=
    G.tag_origin hs (by omega : i-1 ≤ G.k) hm
  · omega
  rw [Nat.sub_add_cancel hp] at hnext hb hall
  have hb' := (G.event hnext).2.2.1
  have he : b = a := ((cornerOf_eq_iff (G.level_fits hi) y hb').mpr
    (Finset.mem_inter.mp hb).2).symm.trans ((cornerOf_eq_iff (G.level_fits hi) y ha).mpr hc)
  subst b
  exact ⟨t,hr,ht,hnext,hall⟩

lemma top_read (hs : G.reached s) (ha : a ∈ G.centers G.k) :
    G.tag s G.k a ≠ .none := by
  obtain ⟨t,ht,h⟩ := hs
  have hx := ht ⟨G.k,by omega⟩ a
  rw [ite_eq_left (show G.k = G.k ∧ a ∈ _ from ⟨rfl,ha⟩)] at hx
  have hp : G.tag t G.k a ≠ .none := by
    rw [tag,dite_eq_left le_rfl]; exact admissible_present hx.2
  rw [G.extend_tag (G.kept h) hp]
  exact hp

lemma quiet (hs : s ∈ G.leaves) : ∀ i a, ¬ G.rule2 s i a := by
  intro i a hi
  let p := fun n => ∃ j y, G.rule2 s j y ∧ G.order (j,y) = n
  have hp : ∃ n, p n := ⟨_,i,a,hi,rfl⟩
  obtain ⟨j,y,hj,he⟩ := Nat.find_spec hp
  apply (Finset.mem_filter.mp hs).2.2 j y
  exact Or.inl ⟨hj,fun l z hz => he.le.trans (Nat.find_min' hp ⟨l,z,hz,rfl⟩)⟩

end ExactHubbard.Layout
