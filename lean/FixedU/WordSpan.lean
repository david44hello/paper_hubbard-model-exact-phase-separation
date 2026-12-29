-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CommonLimit
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {valid : ℕ → Prop} {n : ℕ}

def shiftPoint (a : Offset d) (S : Finset (Offset d)) : ↥S → ↥(shiftSites a S) :=
  fun b => ⟨a+b.val,Finset.mem_image_of_mem _ b.property⟩

def shapeShift (a : Offset d) (sh : Shape d) : Shape d :=
  ⟨shiftSites a sh.sites,pMap (shiftPoint a sh.sites) sh.words⟩

lemma shifted_term {L : ℕ} [NeZero L] (a : Offset d) (sh : Shape d) (S : SetOfSites d L) :
    localTerm [shapeShift a sh] S = localTerm [sh] S := by
  have hp (x : V d L) : place (d := d) x a = (Equiv.addRight (place (d := d) (L := L) 0 a)) x := by
    funext i
    change x i + (a i : ZMod L) = x i + ((0 : V d L) i + (a i : ZMod L))
    simp
  let f := fun x : V d L => if sh.sites.image (place (d := d) x) = S
    then realize (d := d) x sh.words else 0
  have he : ∑ x : V d L, f (place (d := d) x a) = ∑ x, f x := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (place (d := d) (L := L) 0 a)) f)
    exact Finset.sum_congr rfl fun x _ => congrArg f (hp x)
  simp only [localTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    shapeShift,image_place_shiftSites,realize_pMap_shift _ a (shiftPoint a sh.sites) (by intro; rfl)]
  exact he

def box (d : Dim) (n : ℕ) : Finset (Offset d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) n

lemma shift_to_box {sh : Shape d} (hc : sh.sites.card = n)
    (hg : ((ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))).Connected) :
    ∃ a : Offset d, (shapeShift a sh).sites ∈ (box d n).powerset := by
  obtain ⟨x⟩ := hg.nonempty
  let P : Series d := fun k => if k = n then [sh] else []
  have hs : Shapes P := by
    intro k t ht
    by_cases he : k = n
    · subst k
      simp [P] at ht
      subst t
      exact ⟨hc,hg⟩
    · simp [P,he] at ht
  have hb := (hs.fits n sh (by simp [P])).2
  refine ⟨-x.val,Finset.mem_powerset.mpr ?_⟩
  intro b hm
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hh := abs_le.mp (hb y hy x.val x.property i)
  simp only [Pi.add_apply,Pi.neg_apply]
  constructor <;> linarith only [hh.1,hh.2]

abbrev Word (d : Dim) (S : Finset (Offset d)) := List (Orbital d S × Orbital d S)
abbrev Action (d : Dim) := ∀ L : ℕ, ∀ [NeZero L], V d L → Op d L

def action {S : Finset (Offset d)} (w : Word d S) : Action d :=
  fun L [NeZero L] x => realizeWord (d := d) x w

def FiniteWords (d : Dim) : Prop :=
  ∀ S : Finset (Offset d), Set.Finite (Set.range (action (d := d) (S := S)))

def monomial (S : Finset (Offset d)) (w : Action d) : Values d valid n :=
  fun t => LinearMap.toContinuousLinearMap
    (∑ x : V d t.L, if S.image (place (d := d) x) = t.S then w t.L x else 0)

lemma term_cons (S : Finset (Offset d)) (w : Word d S) (c : ℂ) (p : PolynomialOn d S) :
    datum (valid := valid) (n := n) [⟨S,(c,w)::p⟩] =
    c • monomial S (action w) + datum [⟨S,p⟩] := by
  funext t
  simp only [datum,localTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Pi.add_apply,Pi.smul_apply,monomial,action,← map_smul,← map_add,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rfl
  · simp

lemma datum_cons (sh : Shape d) (p : Recipe d) :
    datum (valid := valid) (n := n) (sh::p) = datum [sh] + datum p := by
  funext t
  rw [show sh::p = [sh] ++ p from rfl]
  simp only [datum,append_eq,map_add,Pi.add_apply]

def generators (d : Dim) (valid : ℕ → Prop) (n : ℕ) : Set (Values d valid n) :=
  ⋃ S ∈ (box d n).powerset, (monomial S) '' (Set.range (action (d := d) (S := S)))

lemma finite_generators (hf : FiniteWords d) (valid : ℕ → Prop) (n : ℕ) :
    (generators d valid n).Finite :=
  Finset.finite_toSet _ |>.biUnion (fun S _ => (hf S).image _)

lemma word_span {S : Finset (Offset d)} (hs : S ∈ (box d n).powerset) (p : PolynomialOn d S) :
    datum [⟨S,p⟩] ∈ Submodule.span ℂ (generators d valid n) := by
  induction p with
  | nil =>
    have he : datum (valid := valid) (n := n) [⟨S,[]⟩] = 0 := by
      funext t
      simp [datum,localTerm,realize]
    rw [he]
    exact Submodule.zero_mem _
  | cons z l ih =>
    rcases z with ⟨c,w⟩
    rw [term_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) ih
    exact Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨hs,⟨_,⟨w,rfl⟩,rfl⟩⟩⟩

lemma space_span (d : Dim) (valid : ℕ → Prop) (n : ℕ) :
    space d valid n ≤ Submodule.span ℂ (generators d valid n) := by
  rintro _ ⟨p,hp,rfl⟩
  induction p with
  | nil =>
    have he : datum (d := d) (valid := valid) (n := n) [] = 0 := by
      funext t; simp [datum,localTerm]
    rw [he]
    exact Submodule.zero_mem _
  | cons sh p ih =>
    obtain ⟨hc,hg⟩ := hp sh (by simp)
    obtain ⟨a,ha⟩ := shift_to_box hc hg
    have he : datum (valid := valid) (n := n) [sh] = datum [shapeShift a sh] := by
      funext t; rw [datum,datum,shifted_term]
    rw [datum_cons,he]
    exact Submodule.add_mem _ (word_span ha (shapeShift a sh).words)
      (ih (fun t ht => hp t (by simp [ht])))

theorem limits_of_words (hf : FiniteWords d) : ClosedLimits d := by
  apply limit_of_finite
  intro valid n
  let : FiniteDimensional ℂ (Submodule.span ℂ (generators d valid n)) :=
    FiniteDimensional.span_of_finite ℂ (finite_generators hf valid n)
  exact Submodule.finiteDimensional_of_le (space_span d valid n)

end BeforeCut

end FixedU
