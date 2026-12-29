-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedSurface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}

def occupy (A : SetOfSites d L) (ζ : TJConf ↥A) : Occupation d L :=
  emb (fun x => if h : x ∈ A then ζ ⟨x,h⟩ else none)

lemma occupy_mem {ζ : TJConf ↥A} {x : V d L} (hx : x ∈ A) (s : Fin 2) :
    (x,s) ∈ occupy (d := d) A ζ ↔ ζ ⟨x,hx⟩ = some s := by
  simp [occupy,hx]

lemma occupy_injective (A : SetOfSites d L) :
    Function.Injective (occupy (d := d) A) := by
  intro ζ ζ' h
  have he := emb_injective h
  funext x
  simpa only [dite_eq_left x.property] using congrFun he x.val

lemma occupy_subset (ζ : TJConf ↥A) : occupy (d := d) A ζ ⊆ Swap.sites A := by
  rintro ⟨x,s⟩ hx
  by_contra h
  simp [occupy,show x ∉ A from mt (Swap.sites_mem _ _ _).mpr h] at hx

lemma occupy_restrict (A : SetOfSites d L) (ζ : TJConf (V d L)) :
    occupy (d := d) A (restrConf A ζ) = emb ζ ∩ Swap.sites A := by
  ext ⟨x,s⟩
  by_cases hx : x ∈ A <;> simp [occupy,restrConf,Swap.sites_mem,hx]

lemma occupy_holes (A : SetOfSites d L) (ζ : TJConf ↥A) :
    holesAt (d := d) A (occupy A ζ) = (holes ζ).card := by
  unfold holesAt
  symm
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    have he := (mem_holes _ _).mp hx
    exact Finset.mem_filter.mpr ⟨x.property,by simp [occupy_mem x.property, he]⟩
  · intro x hx y hy h
    exact Subtype.ext h
  intro x hx
  obtain ⟨hx,h₀,h₁⟩ := Finset.mem_filter.mp hx
  refine ⟨⟨x,hx⟩,(mem_holes _ _).mpr ?_,rfl⟩
  cases he : ζ ⟨x,hx⟩ with
  | none => rfl
  | some s =>
    fin_cases s
    · exact (h₀ ((occupy_mem hx _).mpr he)).elim
    · exact (h₁ ((occupy_mem hx _).mpr he)).elim

def triOrder (A B : SetOfSites d L) (X : Occupation d L) :=
  ordered (d := d) (A ∪ B) X * ordered (d := d) A (X ∩ Swap.sites (A ∪ B))

lemma triple_emb (hd : Disjoint A B) (F : Tri d L) (ζ : TJConf (V d L)) :
    triple A B F (emb ζ) =
    (triOrder (d := d) A B (emb ζ) : ℂ) *
      F (occupy A (restrConf A ζ)) (occupy B (restrConf B ζ))
        (occupy (layer A B) (restrConf (layer A B) ζ)) := by
  have ha : (emb ζ ∩ Swap.sites (A ∪ B)) ∩ Swap.sites A = emb ζ ∩ Swap.sites A := by
    ext ⟨x,s⟩; simp only [Finset.mem_inter,Swap.sites_mem,Finset.mem_union]; tauto
  have hb : (emb ζ ∩ Swap.sites (A ∪ B)) \ Swap.sites A = emb ζ ∩ Swap.sites B := by
    ext ⟨x,s⟩
    have hh : x ∈ B → x ∉ A := fun hx => Finset.disjoint_right.mp hd hx
    simp only [Finset.mem_inter,Finset.mem_sdiff,Swap.sites_mem,Finset.mem_union]
    tauto
  have hc : emb ζ \ Swap.sites (A ∪ B) = emb ζ ∩ Swap.sites (layer A B) := by
    ext ⟨x,s⟩; simp [Swap.sites_mem,not_or]
  rw [triple,sew,vacuum_cross,sew,vacuum_cross,ha,hb,hc,occupy_restrict,occupy_restrict,
    occupy_restrict,triOrder,Complex.ofReal_mul,mul_assoc]
  rfl

variable {α ι : Type} [Fintype α]

def localRows (A : SetOfSites d L) (r : TJConf ↥A → ℝ)
    (u : ι → Occupation d L → Fock α) (i : ι × ↥A.powerset) (ζ : TJConf ↥A) :=
  (r ζ : ℂ) • cutRow A i.2.val (u i.1) (occupy A ζ)

theorem local_fixed (A : SetOfSites d L) (r : TJConf ↥A → ℝ)
    (u : ι → Occupation d L → Fock α) :
    HasFixedHoleSector (localRows A r (split (d := d) A u)) := by
  intro i
  refine ⟨(i.1.2.val + i.2.val.card).toNat,?_⟩
  intro ζ Y h
  simp only [localRows,PiLp.smul_apply,smul_eq_mul,cut_sector,occupy_holes] at h
  split at h
  · omega
  simp at h

end ExactHubbard.Coherent
