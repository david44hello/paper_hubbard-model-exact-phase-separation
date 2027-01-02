-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.BondRecipe
public import FixedU.PairSupport
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
namespace Pair
variable {d : Dim} {L : ℕ} [NeZero L] {S : Finset (Offset d)}

def pNum (a : ↥S) : PolynomialOn d S :=
  pAdd (pGen (a,0) (a,0)) (pGen (a,1) (a,1))

def pSingle (a : ↥S) : PolynomialOn d S :=
  pMul (pNum a) (pSub (pSmul 2 pOne) (pNum a))

def spinRow (i : Fin 3) (a : ↥S) (σ : Fin 2) : PolynomialOn d S :=
  pAdd (pSmul (pauli i σ 0 / 2) (pGen (a,σ) (a,0)))
    (pSmul (pauli i σ 1 / 2) (pGen (a,σ) (a,1)))

def pSpin (i : Fin 3) (a : ↥S) : PolynomialOn d S :=
  pAdd (spinRow i a 0) (spinRow i a 1)

def pPair (a b : ↥S) : PolynomialOn d S :=
  let F := fun i => pMul (pSpin i a) (pSpin i b)
  pSub (pSmul (1/4) (pMul (pSingle a) (pSingle b))) (pAdd (F 0) (pAdd (F 1) (F 2)))

lemma num_realize (x : V d L) (a : ↥S) :
    realize (d := d) x (pNum a) = siteNumber (place (d := d) x a.val) := by
  simp only [pNum,realize_pAdd,realize_pGen,siteNumber,Fin.sum_univ_two]

lemma single_realize (x : V d L) (a : ↥S) :
    realize (d := d) x (pSingle a) = singleOp (place (d := d) x a.val) := by
  simp only [pSingle,realize_pMul,num_realize,realize_pSub,realize_pSmul,realize_pOne,singleOp]
  rw [show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul,one_add_one_eq_two]

lemma spin_realize (x : V d L) (i : Fin 3) (a : ↥S) :
    realize (d := d) x (pSpin i a) = spinOp i (place (d := d) x a.val) := by
  simp only [pSpin,spinRow,realize_pAdd,realize_pSmul,realize_pGen,spinOp,Fin.sum_univ_two]

lemma pair_realize (x : V d L) (a b : ↥S) :
    realize (d := d) x (pPair a b) =
    singletOp (place (d := d) x a.val) (place (d := d) x b.val) := by
  simp only [pPair,realize_pSub,realize_pSmul,realize_pMul,single_realize,
    realize_pAdd,spin_realize,singletOp,Fin.sum_univ_three,add_assoc]

def pCore (U : ℝ) (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pSub (pVZero i) (pSmul ((exchangeJ U/2:ℝ):ℂ)
    (pAdd (pPair (bondEnd0 i) (bondEnd1 i)) (pPair (bondEnd1 i) (bondEnd0 i))))

def core (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L :=
  vZeroTerm - ((exchangeJ U/2:ℝ):ℂ) • singletTerm

def coreSeries (d : Dim) (U : ℝ) : Series d := fun n =>
  if n = 2 then (List.finRange d.toNat).map (fun i => ⟨bondSites i,pCore U i⟩) else []

lemma core_shapes (d : Dim) (U : ℝ) : Shapes (coreSeries d U) := by
  intro n sh h
  by_cases hn : n = 2
  · subst n
    simp only [coreSeries,ite_true,List.mem_map] at h
    obtain ⟨i,_,rfl⟩ := h
    exact bondSites_card_and_connected i
  · simp [coreSeries,hn] at h

lemma core_realize (x : V d L) (i : Fin d.toNat) (U : ℝ) (hl : 1 < L) :
    realize (d := d) x (pCore U i) = core d L U (torusBond i x) := by
  rw [pCore,realize_pSub,realize_pVZero hl,realize_pSmul,realize_pAdd,pair_realize,
    pair_realize,core,Pi.sub_apply,Pi.smul_apply,torusBond,singletTerm_bond (torusBond_adj hl i x)]
  simp only [bondEnd0,bondEnd1,place_zero,place_unitOffset]

lemma core_agrees (U : ℝ) (hL : 2 < L) :
    Agrees (coreSeries d U) (core d L U) := by
  intro T _
  have hz (hne : ¬∃ i x, torusBond (d := d) (L := L) i x = T) : core d L U T = 0 := by
    have hv : ∀ i x, torusBond (d := d) (L := L) i x ≠ T := fun i x he => hne ⟨i,x,he⟩
    have hn : ¬IsBond (d := d) T := by
      rintro ⟨x,y,hxy,he⟩
      exact hne (exists_torusBond_of_adj hxy he)
    rw [core,Pi.sub_apply,Pi.smul_apply,singletTerm_zero hn,
      vZeroTerm_eq_zero_of_not_torusBond hv,smul_zero,sub_zero]
  by_cases hS : T.card = 2
  · rw [coreSeries,ite_eq_left hS,localTerm,List.map_map,← Fin.sum_univ_def]
    simp only [Function.comp_apply,image_place_bondSites]
    by_cases hex : ∃ i x, torusBond (d := d) (L := L) i x = T
    · obtain ⟨i₀,x₀,hix⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single x₀]
        · rw [ite_eq_left hix, core_realize _ _ U (by omega),hix]
        · intro x _ hx
          exact ite_eq_right fun h => hx (torusBond_inj hL (h.trans hix.symm)).2
        · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun x _ =>
          ite_eq_right fun h => hi (torusBond_inj hL (h.trans hix.symm)).1
      · simp
    · rw [hz hex]
      exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ =>
        ite_eq_right fun h => hex ⟨i,x,h⟩).symm
  · rw [hz (by rintro ⟨i,x,h⟩; exact hS (h ▸ torusBond_card (by omega) i x))]
    simp [coreSeries,hS,localTerm]

end Pair

end ExactHubbard
