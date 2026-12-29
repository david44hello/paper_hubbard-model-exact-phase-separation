-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BRecPoly
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace Words

def Sign := {z : ℝ // z*z = 1}

lemma sign_values (x : Sign) : x.val = 1 ∨ x.val = -1 := by
  exact sq_eq_one_iff.mp ((sq x.val).trans x.property)

noncomputable instance : Fintype Sign :=
  Fintype.ofInjective (fun z : Sign => decide (z.val = 1)) (by
    intro a b h
    apply Subtype.ext
    have he : a.val = 1 ↔ b.val = 1 := by simpa using h
    rcases sign_values a with ha|ha
    · exact ha.trans (he.mp ha).symm
    · rcases sign_values b with hb|hb
      · linarith [he.mpr hb]
      · exact ha.trans hb.symm)

def times (a b : Sign) : Sign :=
  ⟨a.val*b.val,by rw [mul_mul_mul_comm,a.property,b.property,mul_one]⟩

def unit : Sign := ⟨1,one_mul _⟩

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

abbrev Table (Ω : Type) :=
  (Ω → Ω → Bool) × (Ω → Ω → Sign) × (Ω → Bool) × (Ω → Sign)

def pair (i j : ι) : Sign := ⟨orbSign i j,by unfold orbSign;split <;> norm_num⟩

def record (p : Ω → ι) (X : Finset ι) : Table Ω :=
  (fun i j => decide (p i = p j),fun i j => pair (p i) (p j),
    fun i => decide (p i ∈ X),fun i => ⟨jwSign (p i) X,jwSign_mul_self _ _⟩)

def update (s : Table Ω) (i : Ω) (b : Bool) : Table Ω :=
  (s.1,s.2.1,fun j => if s.1 j i then b else s.2.2.1 j,
    fun j => times (s.2.1 i j) (s.2.2.2 j))

lemma sign_insert {a : ι} {X : Finset ι} (h : a ∉ X) (b : ι) :
    jwSign b (insert a X) = orbSign a b * jwSign b X :=
  Finset.prod_insert h

lemma sign_erase {a : ι} {X : Finset ι} (h : a ∈ X) (b : ι) :
    jwSign b (X.erase a) = orbSign a b * jwSign b X := by
  have he := sign_insert (Finset.notMem_erase a X) b
  rw [Finset.insert_erase h] at he
  rw [he,← mul_assoc,show orbSign a b * orbSign a b = 1 from (pair a b).property,one_mul]

lemma self_sign {a : ι} {X : Finset ι} (h : a ∈ X) : jwSign a (X.erase a) = jwSign a X := by
  rw [sign_erase h]
  simp [orbSign]

lemma table_insert (p : Ω → ι) (X : Finset ι) (i : Ω) (h : p i ∉ X) :
    update (record p X) i true = record p (insert (p i) X) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext j
    by_cases hj : p j = p i <;> simp [update,record,hj]
  · funext j
    exact Subtype.ext (sign_insert h (p j)).symm

lemma table_erase (p : Ω → ι) (X : Finset ι) (i : Ω) (h : p i ∈ X) :
    update (record p X) i false = record p (X.erase (p i)) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext j
    by_cases hj : p j = p i <;> simp [update,record,hj]
  · funext j
    exact Subtype.ext (sign_erase h (p j)).symm

lemma table_unique (p : Ω → ι) (X Y : Finset ι) (h : record p X = record p Y)
    (he : ∀ a, a ∉ Set.range p → (a ∈ X ↔ a ∈ Y)) : X = Y := by
  ext a
  by_cases ha : a ∈ Set.range p
  · obtain ⟨i,rfl⟩ := ha
    have hm := congrArg (fun s : Table Ω => s.2.2.1 i) h
    simpa [record] using hm
  · exact he a ha

end Words

end FixedU
