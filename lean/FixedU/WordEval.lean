-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WordTable
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace Words
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

def run : List (Ω × Ω) → Table Ω → Option (Sign × Table Ω)
  | [], s => some (unit,s)
  | (i,j)::w, s =>
    if s.2.2.1 i then
      let a := update s i false
      if a.2.2.1 j then none else
        (run w (update a j true)).map fun r =>
          (times (a.2.2.2 i) (times (a.2.2.2 j) r.1),r.2)
    else none

def operator (p : Ω → ι) (w : List (Ω × Ω)) : Module.End ℂ (Fock ι) :=
  (w.map fun ij => create (p ij.1) * annihilate (p ij.2)).prod

def agreesAway (p : Ω → ι) (X Y : Finset ι) := ∀ a, a ∉ Set.range p → (a ∈ X ↔ a ∈ Y)

def Outcome (p : Ω → ι) (ψ : Fock ι) (X : Finset ι) (z : ℂ) : Option (Sign × Table Ω) → Prop
  | none => z = 0
  | some (c,s) => ∃ Y, record p Y = s ∧ agreesAway p X Y ∧ z = (c.val:ℂ) * ψ Y

lemma deterministic {p : Ω → ι} {ψ : Fock ι} {X : Finset ι} {z z' : ℂ}
    {t : Option (Sign × Table Ω)} (h : Outcome p ψ X z t) (h' : Outcome p ψ X z' t) :
    z = z' := by
  rcases t with _|⟨c,s⟩
  · exact (show z = 0 from h).trans (show z' = 0 from h').symm
  · obtain ⟨Y,hy,ha,hz⟩ := h
    obtain ⟨Y',hy',ha',hz'⟩ := h'
    have he := table_unique p Y Y' (hy.trans hy'.symm) (fun a hm =>
      (ha a hm).symm.trans (ha' a hm))
    rw [hz,hz',he]

lemma correct (p : Ω → ι) (ψ : Fock ι) (w : List (Ω × Ω)) (X : Finset ι) :
    Outcome p ψ X (operator p w ψ X) (run w (record p X)) := by
  induction w generalizing X with
  | nil =>
    refine ⟨X,rfl,fun _ _ => Iff.rfl,?_⟩
    simp [operator,unit]
  | cons ij w ih =>
    rcases ij with ⟨i,j⟩
    have hm (u : Ω) (Y : Finset ι) : (record p Y).2.2.1 u = true ↔ p u ∈ Y :=
      decide_eq_true_iff
    rw [show operator p ((i,j)::w) = create (p i) * annihilate (p j) * operator p w from rfl,
      Module.End.mul_apply,Module.End.mul_apply,create_apply,run]
    by_cases hi : p i ∈ X
    · rw [ite_eq_left hi,ite_eq_left ((hm i X).mpr hi),table_erase p X i hi,annihilate_apply]
      dsimp only
      by_cases hj : p j ∈ X.erase (p i)
      · rw [ite_eq_left hj,ite_eq_left ((hm j _).mpr hj),mul_zero]
        exact rfl
      rw [ite_eq_right hj,ite_eq_right (mt (hm j _).mp hj),table_insert p _ _ hj]
      let Y := insert (p j) (X.erase (p i))
      have h1 := ih Y
      change Outcome p ψ X _ ((run w (record p Y)).map _)
      cases hres : run w (record p Y) with
      | none =>
        rw [hres] at h1
        have hz : operator p w ψ Y = 0 := h1
        simp [Outcome,Y] at hz ⊢
        simp [hz]
      | some out =>
        rcases out with ⟨c,s⟩
        rw [hres] at h1
        obtain ⟨Z,hZ,hout,hval⟩ := h1
        refine ⟨Z,hZ,?_,?_⟩
        · intro a ha
          have hai : a ≠ p i := fun he => ha ⟨i,he.symm⟩
          have haj : a ≠ p j := fun he => ha ⟨j,he.symm⟩
          rw [← hout a ha]
          simp [Y,hai,haj]
        · unfold Y at hval
          rw [hval]
          simp only [record,times,Complex.ofReal_mul,mul_assoc]
    · rw [ite_eq_right hi,ite_eq_right (mt (hm i X).mp hi)]
      exact rfl

lemma eq_of_run (p : Ω → ι) {w w' : List (Ω × Ω)} (he : run w = run w') :
    operator p w = operator p w' := by
  apply LinearMap.ext
  intro ψ
  ext X
  have h := correct p ψ w X
  rw [he] at h
  exact deterministic h (correct p ψ w' X)

end Words

end FixedU
