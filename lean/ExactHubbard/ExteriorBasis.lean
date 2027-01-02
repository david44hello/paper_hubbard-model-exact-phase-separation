-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExteriorMap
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

variable {d : Dim} {L : ℕ} [NeZero L] (A : SetOfSites d L)

/-- The auxiliary data consist of the spectator modes and the exterior
doublon set. No record of the exterior hole positions is made. -/
abbrev Tag (d : Dim) (L : ℕ) [NeZero L] := Occupation d L × SetOfSites d L

def basis (Y : Occupation d L) : Tag d L × TJConf ↥Aᶜ :=
  ((Y ∩ Swap.sites A, Aᶜ ∩ doublons (d := d) Y),
    fun x => if (x.val,0) ∈ Y then some 0 else if (x.val,1) ∈ Y then some 1 else none)

lemma basis_inj : Function.Injective (basis (d := d) A) := by
  intro X Y h
  have h₁ : X ∩ Swap.sites (d := d) A = Y ∩ Swap.sites (d := d) A :=
    congrArg (fun t => t.1.1) h
  have h₂ : Aᶜ ∩ doublons (d := d) X = Aᶜ ∩ doublons (d := d) Y :=
    congrArg (fun t => t.1.2) h
  ext ⟨x,i⟩
  by_cases hx : x ∈ A
  · simpa only [Finset.mem_inter,Swap.sites_mem,hx,and_true] using
      Finset.ext_iff.mp h₁ (x,i)
  have hc := Finset.mem_compl.mpr hx
  have he := congrFun (congrArg Prod.snd h) (⟨x,hc⟩ : ↥Aᶜ)
  have hd := Finset.ext_iff.mp h₂ x
  simp only [Finset.mem_inter,hc,true_and,FixedU.doublons,Finset.mem_filter,Finset.mem_univ] at hd
  simp only [basis] at he
  by_cases a : (x,(0:Fin 2)) ∈ X <;> by_cases b : (x,(1:Fin 2)) ∈ X <;>
    by_cases c : (x,(0:Fin 2)) ∈ Y <;> by_cases e : (x,(1:Fin 2)) ∈ Y <;>
      fin_cases i <;> simp_all

def encode (σ : Occupation d L → ℂ) (ψ : Vec d L) :=
  Function.extend (basis (d := d) A) (fun Y => σ Y * ψ Y) (0 : Tag d L × TJConf ↥Aᶜ → ℂ)

lemma encode_inner (σ : Occupation d L → ℂ) (hσ : ∀ Y, conj (σ Y) * σ Y = 1)
    (ψ φ : Vec d L) :
    (∑ t, ∑ η, ⟪encode A σ ψ (t,η),encode A σ φ (t,η)⟫_ℂ) = ⟪ψ,φ⟫_ℂ := by
  let H := fun p => ⟪encode A σ ψ p,encode A σ φ p⟫_ℂ
  have he : (∑ p, H p) = ⟪ψ,φ⟫_ℂ := by
    rw [PiLp.inner_apply]
    symm
    refine Fintype.sum_of_injective (basis (d := d) A) (basis_inj A) _ _ ?_ ?_
    · intro p hp
      simp [H,encode,Function.extend_apply' _ _ _ hp]
    intro Y
    unfold H encode
    rw [(basis_inj A).extend_apply,(basis_inj A).extend_apply]
    simp only [RCLike.inner_apply,map_mul]
    linear_combination - (φ Y * conj (ψ Y)) * hσ Y
  rw [Fintype.sum_prod_type] at he
  exact he

def rows (g : Occupation d L → ℝ) (σ : Occupation d L → ℂ) (f : Ensemble d L)
    (i : Fin f.n × Tag d L) (X : Occupation d L) (η : TJConf ↥Aᶜ) :=
  encode A σ (separate A g (f.v i.1) X) (i.2,η)

end ExactHubbard.Coherent
