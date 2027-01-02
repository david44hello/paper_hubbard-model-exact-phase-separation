-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TerminalSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {j : ℕ} {x : V d L}

def labels (j : ℕ) : Finset Mark := Finset.univ.filter (admissibleMark j)

def writeMark (s : G.Record) (j : ℕ) (x : V d L) (m : Mark) :=
  G.fill s (fun _ _ => m) j {x}

lemma written (s : G.Record) (hj : j ≤ G.k) (x : V d L) (m : Mark) :
    G.tag (G.writeMark s j x m) j x = m := by
  simp [tag,hj,writeMark,fill]

lemma write_in_batch (hj : j ≤ G.k) (hx : G.tag s j x = .none)
    {m : Mark} (hm : m ∈ labels j) :
    G.writeMark s j x m ∈ G.batch s j {x} := by
  rw [G.batch_iff]
  intro i y
  simp only [writeMark,fill,Finset.mem_singleton]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [tag,dite_eq_left hj] at hx
    exact ⟨hx,(Finset.mem_filter.mp hm).2⟩
  · rfl

lemma single_batch (hj : j ≤ G.k) (hx : G.tag s j x = .none) (f : G.Record → ℝ) :
    ∑ t ∈ G.batch s j {x}, f t = ∑ m ∈ labels j, f (G.writeMark s j x m) := by
  symm
  refine Finset.sum_bij (fun m _ => G.writeMark s j x m)
    (fun _ hm => G.write_in_batch hj hx hm) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ he
    have h := congrArg (fun t => G.tag t j x) he
    simpa only [G.written _ hj] using h
  intro t ht
  have ha := (G.batch_iff _ _ _ _).mp ht
  let m := G.tag t j x
  have hm : m ∈ labels j := by
    have h := ha ⟨j,by omega⟩ x
    simp only [Finset.mem_singleton,and_self,ite_true] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [m,tag,hj] using h.2⟩
  refine ⟨m,hm,?_⟩
  funext i y
  have h := ha i y
  simp only [writeMark,fill,Finset.mem_singleton] at *
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [m,tag,hj]
  · rename_i he
    rw [ite_eq_right he] at h
    exact h.symm

end ExactHubbard.Layout
