-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.InverseFirst
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

section GeneralInverseRecipe

def pSumRange {T : Finset (Offset d)} : ℕ → (ℕ → PolynomialOn d T) → PolynomialOn d T
  | 0, _ => pZero
  | m + 1, f => pAdd (pSumRange m f) (f m)

lemma realize_pSumRange {T : Finset (Offset d)} (x : V d L) (m : ℕ)
    (f : ℕ → PolynomialOn d T) :
    realize (d := d) x (pSumRange m f) =
      ∑ k ∈ Finset.range m, realize (d := d) x (f k) := by
  induction m with
  | zero => simp [pSumRange, realize_pZero]
  | succ m ih => rw [pSumRange, realize_pAdd, ih, Finset.sum_range_succ]

def pCountDoublonsList {T : Finset (Offset d)} : List ↥T → ℕ → PolynomialOn d T
  | [], 0 => pOne
  | [], _ + 1 => pZero
  | a :: l, 0 => pMul (pNoDouble a) (pCountDoublonsList l 0)
  | a :: l, k + 1 =>
      pAdd (pMul (pDouble a) (pCountDoublonsList l k))
        (pMul (pNoDouble a) (pCountDoublonsList l (k + 1)))

private lemma doubleOp_apply_mem (z : V d L) (ψ : Vec d L) (X : Occupation d L) :
    doubleOp z ψ X = if z ∈ doublons (d := d) X then ψ X else 0 := by
  simp only [double_apply (d := d), doublons, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma one_sub_doubleOp_apply_mem (z : V d L) (ψ : Vec d L) (X : Occupation d L) :
    ((1 : Op d L) - doubleOp z) ψ X = if z ∈ doublons (d := d) X then 0 else ψ X := by
  rw [LinearMap.sub_apply, Module.End.one_apply, PiLp.sub_apply, doubleOp_apply_mem]
  split_ifs <;> simp

lemma realize_pCountDoublonsList {T : Finset (Offset d)} (x : V d L) :
    ∀ (l : List ↥T), (l.map fun a : ↥T => place (d := d) x a.val).Nodup →
      ∀ k : ℕ,
        realize (d := d) x (pCountDoublonsList l k) =
          localDoublonProj ((l.map fun a : ↥T => place (d := d) x a.val).toFinset) k
  | [], _, 0 => by
    apply LinearMap.ext; intro ψ; ext X
    simp [pCountDoublonsList, realize_pOne, localDoublonProj_apply]
  | [], _, _ + 1 => by
    apply LinearMap.ext; intro ψ; ext X
    simp [pCountDoublonsList, realize_pZero, localDoublonProj_apply]
  | a :: l, hnd, 0 => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    set z := place (d := d) x a.val
    set S' := (l.map fun b : ↥T => place (d := d) x b.val).toFinset
    have hzS' : z ∉ S' := by simpa [S'] using hnot
    rw [pCountDoublonsList, realize_pMul, realize_pNoDouble,
      realize_pCountDoublonsList x l hnd' 0, List.map_cons, List.toFinset_cons]
    apply LinearMap.ext; intro ψ; ext X
    rw [Module.End.mul_apply, one_sub_doubleOp_apply_mem,
      localDoublonProj_apply, localDoublonProj_apply]
    by_cases hzD : z ∈ doublons (d := d) X
    · have hins : insert z S' ∩ doublons (d := d) X = insert z (S' ∩ doublons (d := d) X) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwS, hwD⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hwS, hwD⟩]
        · rintro (rfl | ⟨hwS, hwD⟩) <;> [exact ⟨Or.inl rfl, hzD⟩; exact ⟨Or.inr hwS, hwD⟩]
      have hz_inter : z ∉ S' ∩ doublons (d := d) X := fun h => hzS' (Finset.mem_inter.mp h).1
      rw [ite_eq_left hzD, hins, Finset.card_insert_of_notMem hz_inter]
      simp
    · have hins : insert z S' ∩ doublons (d := d) X = S' ∩ doublons (d := d) X := by
        ext w; by_cases hw : w = z <;> simp [hw, hzD]
      rw [ite_eq_right hzD, hins]
  | a :: l, hnd, k + 1 => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    set z := place (d := d) x a.val
    set S' := (l.map fun b : ↥T => place (d := d) x b.val).toFinset
    have hzS' : z ∉ S' := by simpa [S'] using hnot
    rw [pCountDoublonsList, realize_pAdd, realize_pMul, realize_pMul,
      realize_pDouble, realize_pNoDouble,
      realize_pCountDoublonsList x l hnd' k,
      realize_pCountDoublonsList x l hnd' (k + 1),
      List.map_cons, List.toFinset_cons]
    apply LinearMap.ext; intro ψ; ext X
    rw [LinearMap.add_apply, PiLp.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      doubleOp_apply_mem, one_sub_doubleOp_apply_mem,
      localDoublonProj_apply, localDoublonProj_apply, localDoublonProj_apply]
    by_cases hzD : z ∈ doublons (d := d) X
    · have hins : insert z S' ∩ doublons (d := d) X = insert z (S' ∩ doublons (d := d) X) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwS, hwD⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hwS, hwD⟩]
        · rintro (rfl | ⟨hwS, hwD⟩) <;> [exact ⟨Or.inl rfl, hzD⟩; exact ⟨Or.inr hwS, hwD⟩]
      have hz_inter : z ∉ S' ∩ doublons (d := d) X := fun h => hzS' (Finset.mem_inter.mp h).1
      rw [ite_eq_left hzD, ite_eq_left hzD, add_zero, hins,
        Finset.card_insert_of_notMem hz_inter]
      simp [S']
    · have hins : insert z S' ∩ doublons (d := d) X = S' ∩ doublons (d := d) X := by
        ext w; by_cases hw : w = z <;> simp [hw, hzD]
      rw [ite_eq_right hzD, ite_eq_right hzD, zero_add, hins]

def pCountDoublons (T : Finset (Offset d)) (k : ℕ) : PolynomialOn d T :=
  pCountDoublonsList T.attach.toList k

lemma realize_pCountDoublons (T : Finset (Offset d)) (x : V d L)
    (hcard : (T.image (place (d := d) x)).card = T.card) (k : ℕ) :
    realize (d := d) x (pCountDoublons T k) =
      localDoublonProj (T.image (place (d := d) x)) k := by
  have hinj : Set.InjOn (place (d := d) x) (T : Set (Offset d)) :=
    Finset.injOn_of_card_image_eq hcard
  have hnd : (T.attach.toList.map fun a : ↥T => place (d := d) x a.val).Nodup := by
    refine (Finset.nodup_toList T.attach).map_on ?_
    intro a _ b _ heq
    exact Subtype.ext (hinj a.property b.property heq)
  have hfin : (T.attach.toList.map fun a : ↥T => place (d := d) x a.val).toFinset =
      T.image (place (d := d) x) := by
    ext y
    simp [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_image]
  rw [pCountDoublons, realize_pCountDoublonsList x T.attach.toList hnd k, hfin]

def pPinchOn {T : Finset (Offset d)} (P : PolynomialOn d T) : PolynomialOn d T :=
  pSumRange (T.card + 1) fun k =>
    pMul (pMul (pCountDoublons T k) P) (pCountDoublons T k)

def pInverseDOn {T : Finset (Offset d)} (P : PolynomialOn d T) : PolynomialOn d T :=
  pSumRange (T.card + 1) fun i =>
    pSumRange (T.card + 1) fun j =>
      pSmul (((i : ℂ) - (j : ℂ))⁻¹)
        (pMul (pMul (pCountDoublons T i) P) (pCountDoublons T j))

theorem realize_pPinchOn {T : Finset (Offset d)} (P : PolynomialOn d T) (x : V d L)
    {S : SetOfSites d L} (hS : T.image (place (d := d) x) = S) (hcard : S.card = T.card) :
    realize (d := d) x (pPinchOn P) = pinchDoublons S (realize (d := d) x P) := by
  have hc : (T.image (place (d := d) x)).card = T.card := by rw [hS, hcard]
  unfold pPinchOn pinchDoublons
  rw [realize_pSumRange, ← hcard]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realize_pMul, realize_pMul, realize_pCountDoublons T x hc k, hS]

theorem realize_pInverseDOn {T : Finset (Offset d)} (P : PolynomialOn d T) (x : V d L)
    {S : SetOfSites d L} (hS : T.image (place (d := d) x) = S) (hcard : S.card = T.card) :
    realize (d := d) x (pInverseDOn P) = inverseD S (realize (d := d) x P) := by
  have hc : (T.image (place (d := d) x)).card = T.card := by rw [hS, hcard]
  unfold pInverseDOn inverseD
  rw [realize_pSumRange, ← hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realize_pSumRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realize_pSmul, realize_pMul, realize_pMul,
    realize_pCountDoublons T x hc i, realize_pCountDoublons T x hc j, hS]

private lemma map_list_sum_linear {f : Op d L → Op d L}
    (h0 : f 0 = 0) (hadd : ∀ A B, f (A + B) = f A + f B) (l : List (Op d L)) :
    f l.sum = (l.map f).sum := by
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.sum_cons, List.map_cons, hadd, ih]

private lemma map_finset_sum_linear {α : Type*} {f : Op d L → Op d L}
    (h0 : f 0 = 0) (hadd : ∀ A B, f (A + B) = f A + f B)
    (s : Finset α) (g : α → Op d L) :
    f (∑ a ∈ s, g a) = ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

def pinchDoublonsShape (sh : Shape d) : Shape d :=
  ⟨sh.sites, pPinchOn sh.words⟩

def pinchDoublonsRecipe (p : Recipe d) : Recipe d :=
  p.map pinchDoublonsShape

def pinchDoublonsSeries (Q : Series d) : Series d :=
  fun n => pinchDoublonsRecipe (Q n)

def inverseDShape (sh : Shape d) : Shape d :=
  ⟨sh.sites, pInverseDOn sh.words⟩

def inverseDRecipe (p : Recipe d) : Recipe d :=
  p.map inverseDShape

def inverseDSeries (Q : Series d) : Series d :=
  fun n => inverseDRecipe (Q n)

theorem pinchDoublonsSeries_shapes {Q : Series d} (hQ : Shapes Q) :
    Shapes (pinchDoublonsSeries Q) := by
  intro n sh hsh
  simp only [pinchDoublonsSeries, pinchDoublonsRecipe, List.mem_map] at hsh
  obtain ⟨sh₀, hsh₀, rfl⟩ := hsh
  exact hQ n sh₀ hsh₀

theorem inverseDSeries_shapes {Q : Series d} (hQ : Shapes Q) :
    Shapes (inverseDSeries Q) := by
  intro n sh hsh
  simp only [inverseDSeries, inverseDRecipe, List.mem_map] at hsh
  obtain ⟨sh₀, hsh₀, rfl⟩ := hsh
  exact hQ n sh₀ hsh₀

theorem pinchDoublonsSeries_agrees {Q : Series d} {F : Family d L}
    (hQ : Shapes Q) (hF : Agrees Q F) :
    Agrees (pinchDoublonsSeries Q) (fun S => pinchDoublons S (F S)) := by
  have hp0 : ∀ S : SetOfSites d L, pinchDoublons S (0 : Op d L) = 0 := fun S => by
    simp [pinchDoublons]
  have hpadd : ∀ (S : SetOfSites d L) (A B : Op d L),
      pinchDoublons S (A + B) = pinchDoublons S A + pinchDoublons S B := fun S A B => by
    unfold pinchDoublons
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, add_mul]
  intro S hSL
  dsimp only
  rw [hF S hSL]
  unfold localTerm pinchDoublonsSeries pinchDoublonsRecipe
  rw [map_list_sum_linear (hp0 S) (hpadd S), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun sh hsh => ?_
  simp only [Function.comp_apply, pinchDoublonsShape]
  rw [map_finset_sum_linear (hp0 S) (hpadd S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hS : sh.sites.image (place (d := d) x) = S
  · simp only [hS, ↓reduceIte]
    exact (realize_pPinchOn sh.words x hS (hQ S.card sh hsh).1.symm).symm
  · simp only [hS, ↓reduceIte, hp0 S]

theorem inverseDSeries_agrees {Q : Series d} {F : Family d L}
    (hQ : Shapes Q) (hF : Agrees Q F) :
    Agrees (inverseDSeries Q) (fun S => inverseD S (F S)) := by
  intro S hSL
  dsimp only
  rw [hF S hSL]
  unfold localTerm inverseDSeries inverseDRecipe
  rw [map_list_sum_linear (inverseD_zero S) (inverseD_add S), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun sh hsh => ?_
  simp only [Function.comp_apply, inverseDShape]
  rw [map_finset_sum_linear (inverseD_zero S) (inverseD_add S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hS : sh.sites.image (place (d := d) x) = S
  · simp only [hS, ↓reduceIte]
    exact (realize_pInverseDOn sh.words x hS (hQ S.card sh hsh).1.symm).symm
  · simp only [hS, ↓reduceIte, inverseD_zero S]

end GeneralInverseRecipe

end BeforeCut

end FixedU
