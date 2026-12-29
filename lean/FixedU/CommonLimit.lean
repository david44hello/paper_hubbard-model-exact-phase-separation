-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Common
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

/-- A torus and a marked support, with size restricted to the grade. -/
structure Mark (d : Dim) (valid : ℕ → Prop) (n : ℕ) where
  L : ℕ
  nz : NeZero L
  large : 2 < L
  validAt : valid L
  S : SetOfSites d L
  size : S.card = n
  fits : n < L

instance {d : Dim} {valid : ℕ → Prop} {n : ℕ} (t : Mark d valid n) : NeZero t.L := t.nz

abbrev Values (d : Dim) (valid : ℕ → Prop) (n : ℕ) :=
  (t : Mark d valid n) → (Vec d t.L →L[ℂ] Vec d t.L)

variable {d : Dim} {valid : ℕ → Prop} {n : ℕ}

def values (F : Systems d) : Values d valid n :=
  fun t => LinearMap.toContinuousLinearMap (F t.L t.S)

def OnGrade (n : ℕ) (p : Recipe d) : Prop :=
  ∀ sh ∈ p, sh.sites.card = n ∧
    ((ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))).Connected

def datum (p : Recipe d) : Values d valid n :=
  fun t => LinearMap.toContinuousLinearMap (localTerm p t.S)

def space (d : Dim) (valid : ℕ → Prop) (n : ℕ) : Submodule ℂ (Values d valid n) where
  carrier := {X | ∃ p : Recipe d, OnGrade n p ∧ X = datum p}
  zero_mem' := by
    refine ⟨[],by simp [OnGrade],?_⟩
    funext t
    simp [datum,localTerm]
  add_mem' := by
    rintro X Y ⟨p,hp,rfl⟩ ⟨s,hs,rfl⟩
    refine ⟨p++s,fun sh h => (List.mem_append.mp h).elim (hp sh) (hs sh),?_⟩
    funext t
    simp only [Pi.add_apply,datum,append_eq,map_add]
  smul_mem' := by
    rintro c X ⟨p,hp,rfl⟩
    refine ⟨p.map (scaleShape c),?_,?_⟩
    · intro sh hs
      obtain ⟨s,h,rfl⟩ := List.mem_map.mp hs
      exact hp s h
    · funext t
      simp only [Pi.smul_apply,datum,scale_term,map_smul]

lemma representable {F : Systems d} :
    Common valid F ↔ ∀ n : ℕ, values F ∈ space d valid n := by
  constructor
  · rintro ⟨P,hP,hf⟩ n
    refine ⟨P n,hP n,?_⟩
    funext t
    rw [values,datum,hf t.L t.large t.validAt t.S (by rw [t.size];exact t.fits),t.size]
  · intro h
    have hp (n : ℕ) : ∃ p : Recipe d, OnGrade n p ∧ values (valid := valid) (n := n) F = datum p :=
      h n
    choose P hP he using hp
    refine ⟨P,hP,?_⟩
    intro L inst hl hv S hs
    let t : Mark d valid S.card := ⟨L,inst,hl,hv,S,rfl,hs⟩
    exact LinearMap.toContinuousLinearMap.injective (congrFun (he S.card) t)

theorem limit_of_finite (d : Dim) (h : ∀ valid n, FiniteDimensional ℂ (space d valid n)) :
    ClosedLimits d := by
  intro valid T F ht hs
  apply representable.mpr
  intro n
  have hv : HasSum (fun k => values (valid := valid) (n := n) (T k)) (values F) := by
    refine Pi.hasSum.mpr fun t => ?_
    exact hs t.L t.large t.validAt t.S
  let P := space d valid n
  let : FiniteDimensional ℂ P := h valid n
  have hc : IsClosed (P : Set (Values d valid n)) := P.closed_of_finiteDimensional
  exact hc.mem_of_tendsto hv (Eventually.of_forall fun s =>
    P.sum_mem fun i _ => representable.mp (ht i) n)

end BeforeCut

end FixedU
