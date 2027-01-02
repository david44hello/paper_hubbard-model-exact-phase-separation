-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Tree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def conforms (s ω : G.Record) : Prop :=
  ∀ i x, s i x ≠ .none → s i x = ω i x

def fill (s ω : G.Record) (j : ℕ) (A : SetOfSites d L) : G.Record :=
  fun i y => if i.val = j ∧ y ∈ A then ω i y else s i y

def readSet (s : G.Record) :=
  (Finset.univ : Finset (Fin (G.k+1) × V d L)).filter fun p => s p.1 p.2 ≠ .none

lemma fill_matches {s ω : G.Record} (hs : G.conforms s ω) (j : ℕ) (A : SetOfSites d L) :
    G.conforms (G.fill s ω j A) ω := by
  intro i x h
  unfold fill at h ⊢
  split
  · rfl
  · exact hs i x (by simpa [*] using h)

lemma fill_assign {s ω : G.Record} (hω : ∀ i y, admissibleMark i.val (ω i y))
    (j : ℕ) (A : SetOfSites d L)
    (h : ∀ i : Fin (G.k+1), ∀ y ∈ A, i.val = j → s i y = .none) :
    G.assign s (G.fill s ω j A) j A := by
  intro i y
  unfold fill
  split
  · rename_i hm
    exact ⟨h i y hm.2 hm.1,by rw [← hm.1]; exact hω i y⟩
  · rfl

omit [NeZero L] in
lemma admissible_present {j : ℕ} {m : Mark} (h : admissibleMark j m) : m ≠ .none := by
  intro he
  subst m
  unfold admissibleMark at h
  split at h <;> simp_all

lemma level_dvd {i j : ℕ} (h : i ≤ j) : G.sideAt i ∣ G.sideAt j := by
  induction h with
  | refl => rfl
  | @step j _ ih => exact ih.trans (Nat.mul_dvd_mul (G.nested j) (dvd_refl G.q))

lemma extend_reading {s ω : G.Record} (hs : G.conforms s ω)
    (hω : ∀ i y, admissibleMark i.val (ω i y))
    {i : ℕ} {a : V d L} (h : G.next s i a) :
    ∃ t : G.Record, G.advance s t ∧ G.conforms t ω ∧
      (G.readSet s).card < (G.readSet t).card := by
  have hact : G.active s i a := h.elim (fun h => h.1.1) (fun h => h.2.1.1)
  obtain ⟨hi,hi',ha,_,hn⟩ := hact
  let A := G.centers (i-1) ∩ cube (G.sideAt i) a
  have hu (j : Fin (G.k+1)) (y : V d L) (hy : y ∈ A) (hj : j.val = i-1) : s j y = .none := by
    by_contra he
    obtain ⟨hc,hm⟩ := Finset.mem_inter.mp hy
    refine hn ⟨hi',y,hc,hm,?_⟩
    rw [← hj,tag,dite_eq_left (by omega : j.val ≤ G.k)]
    exact he
  have hmem : a ∈ A := by
    have hh : 0 < G.sideAt i := Nat.mul_pos (G.positive i) G.grid.positive
    refine Finset.mem_inter.mpr ⟨?_,by simp [cube,hh]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c =>
      (G.level_dvd (Nat.sub_le i 1)).trans ((Finset.mem_filter.mp ha).2 c)⟩
  refine ⟨G.fill s ω (i-1) A,⟨i,a,h,G.fill_assign hω _ _ hu⟩,G.fill_matches hs _ _,
    Finset.card_lt_card ⟨?_,?_⟩⟩
  · rintro ⟨j,y⟩ hy
    have he : s j y ≠ .none := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change G.fill s ω (i-1) A j y ≠ .none
    unfold fill
    split
    · exact admissible_present (hω j y)
    · exact he
  · let j : Fin (G.k+1) := ⟨i-1,by omega⟩
    intro hsub
    have ht : (j,a) ∈ G.readSet (G.fill s ω (i-1) A) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change G.fill s ω (i-1) A j a ≠ .none
      rw [fill,ite_eq_left (show j.val = i-1 ∧ a ∈ A from ⟨rfl,hmem⟩)]
      exact admissible_present (hω j a)
    exact (Finset.mem_filter.mp (hsub ht)).2 (hu j a hmem rfl)

/-- Complete a given array of choices, reading only the blocks requested
by the algorithm. Each step increases the number of assigned labels. -/
theorem completion (ω : G.Record) (hω : ∀ i y, admissibleMark i.val (ω i y)) :
    ∃ s ∈ G.leaves, G.conforms s ω := by
  let s₀ := G.fill (fun _ _ => .none) ω G.k (G.centers G.k)
  let pool := Finset.univ.filter fun s =>
    Relation.ReflTransGen G.advance s₀ s ∧ G.conforms s ω
  have hs₀ : s₀ ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl,?_⟩
    exact G.fill_matches (fun _ _ h => (h rfl).elim) _ _
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image pool (fun s => (G.readSet s).card) ⟨_,hs₀⟩
  obtain ⟨hreach,hconf⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨s₀,
    G.fill_assign hω _ _ (fun _ _ _ _ => rfl),hreach⟩,?_⟩,hconf⟩
  intro i a hnext
  obtain ⟨t,ht,hm,hgt⟩ := G.extend_reading hconf hω hnext
  exact hgt.not_ge (hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hreach.tail ht,hm⟩))

end Layout

end ExactHubbard
