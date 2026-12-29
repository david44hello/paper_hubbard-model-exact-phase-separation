-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RecipeSupport
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
namespace BeforeCut

section PolyAlgebra
variable {d : Dim} {L : ℕ} [NeZero L]

def realizeWord {S : Finset (Offset d)} (x : V d L)
    (w : List (Orbital d S × Orbital d S)) : Op d L :=
  (w.map fun ij =>
    create (place (d := d) x ij.1.1.val, ij.1.2) *
      annihilate (place (d := d) x ij.2.1.val, ij.2.2)).prod

lemma realize_eq_sum_words {S : Finset (Offset d)} (x : V d L) (P : PolynomialOn d S) :
    realize (d := d) x P = (P.map fun term => term.1 • realizeWord (d := d) x term.2).sum := rfl

lemma realizeWord_nil {S : Finset (Offset d)} (x : V d L) :
    realizeWord (d := d) x ([] : List (Orbital d S × Orbital d S)) = 1 := rfl

lemma realizeWord_singleton {S : Finset (Offset d)} (x : V d L) (u v : Orbital d S) :
    realizeWord (d := d) x [(u, v)] =
      create (place (d := d) x u.1.val, u.2) * annihilate (place (d := d) x v.1.val, v.2) := by
  simp [realizeWord]

lemma realizeWord_append {S : Finset (Offset d)} (x : V d L)
    (w₁ w₂ : List (Orbital d S × Orbital d S)) :
    realizeWord (d := d) x (w₁ ++ w₂) =
      realizeWord (d := d) x w₁ * realizeWord (d := d) x w₂ := by
  simp [realizeWord, List.prod_append]

private lemma star_create_mul_annihilate (u v : V d L × Fin 2) :
    star (create u * annihilate v : Op d L) = create v * annihilate u := by
  rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, create,
    LinearMap.adjoint_adjoint]
  rfl

lemma realizeWord_reverse_swap {S : Finset (Offset d)} (x : V d L)
    (w : List (Orbital d S × Orbital d S)) :
    realizeWord (d := d) x (w.reverse.map fun ij => (ij.2, ij.1)) =
      star (realizeWord (d := d) x w) := by
  induction w with
  | nil => simp [realizeWord]
  | cons ij w ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      realizeWord_append, ih, realizeWord_singleton]
    have hcons : realizeWord (d := d) x (ij :: w) =
        (create (place (d := d) x ij.1.1.val, ij.1.2) *
          annihilate (place (d := d) x ij.2.1.val, ij.2.2)) *
          realizeWord (d := d) x w := by
      simp [realizeWord]
    rw [hcons, star_mul, star_create_mul_annihilate]

lemma place_zero (x : V d L) : place (d := d) x 0 = x := by
  funext j
  simp [place]

lemma place_add (x : V d L) (a b : Offset d) :
    place (d := d) x (a + b) = place (d := d) (place (d := d) x a) b := by
  funext j
  simp [place, add_assoc]

def mapOrb {S₁ S₂ : Finset (Offset d)} (f : ↥S₁ → ↥S₂) (u : Orbital d S₁) : Orbital d S₂ :=
  (f u.1, u.2)

lemma realizeWord_map_shift {S₁ S₂ : Finset (Offset d)} (x : V d L) (a : Offset d)
    (f : ↥S₁ → ↥S₂) (hf : ∀ b : ↥S₁, (f b).val = a + b.val)
    (w : List (Orbital d S₁ × Orbital d S₁)) :
    realizeWord (d := d) x (w.map fun ij => (mapOrb f ij.1, mapOrb f ij.2)) =
      realizeWord (d := d) (place (d := d) x a) w := by
  unfold realizeWord
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro ij _
  simp [mapOrb, hf, place_add]

def pZero {S : Finset (Offset d)} : PolynomialOn d S := []

def pOne {S : Finset (Offset d)} : PolynomialOn d S := [(1, [])]

def pGen {S : Finset (Offset d)} (u v : Orbital d S) : PolynomialOn d S :=
  [(1, [(u, v)])]

def pAdd {S : Finset (Offset d)} (P Q : PolynomialOn d S) : PolynomialOn d S :=
  P ++ Q

def pSmul {S : Finset (Offset d)} (c : ℂ) (P : PolynomialOn d S) : PolynomialOn d S :=
  P.map fun t => (c * t.1, t.2)

def pNeg {S : Finset (Offset d)} (P : PolynomialOn d S) : PolynomialOn d S :=
  pSmul (-1) P

def pSub {S : Finset (Offset d)} (P Q : PolynomialOn d S) : PolynomialOn d S :=
  pAdd P (pNeg Q)

def pMulTerm {S : Finset (Offset d)}
    (t₁ : ℂ × List (Orbital d S × Orbital d S)) (Q : PolynomialOn d S) : PolynomialOn d S :=
  Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

def pMul {S : Finset (Offset d)} : PolynomialOn d S → PolynomialOn d S → PolynomialOn d S
  | [], _ => []
  | t₁ :: P, Q => pAdd (pMulTerm t₁ Q) (pMul P Q)

def pComm {S : Finset (Offset d)} (P Q : PolynomialOn d S) : PolynomialOn d S :=
  pSub (pMul P Q) (pMul Q P)

def pAdjoint {S : Finset (Offset d)} (P : PolynomialOn d S) : PolynomialOn d S :=
  P.map fun t => (star t.1, t.2.reverse.map fun ij => (ij.2, ij.1))

def pMap {S₁ S₂ : Finset (Offset d)} (f : ↥S₁ → ↥S₂) (P : PolynomialOn d S₁) :
    PolynomialOn d S₂ :=
  P.map fun t => (t.1, t.2.map fun ij => (mapOrb f ij.1, mapOrb f ij.2))

lemma realize_pZero {S : Finset (Offset d)} (x : V d L) :
    realize (d := d) x (pZero : PolynomialOn d S) = 0 := rfl

lemma realize_pOne {S : Finset (Offset d)} (x : V d L) :
    realize (d := d) x (pOne : PolynomialOn d S) = 1 := by
  simp [pOne, realize_eq_sum_words, realizeWord_nil]

lemma realize_pGen {S : Finset (Offset d)} (x : V d L) (u v : Orbital d S) :
    realize (d := d) x (pGen u v) =
      create (place (d := d) x u.1.val, u.2) *
        annihilate (place (d := d) x v.1.val, v.2) := by
  simp [pGen, realize_eq_sum_words, realizeWord_singleton]

lemma realize_pAdd {S : Finset (Offset d)} (x : V d L) (P Q : PolynomialOn d S) :
    realize (d := d) x (pAdd P Q) = realize (d := d) x P + realize (d := d) x Q := by
  simp [pAdd, realize_eq_sum_words, List.sum_append]

lemma realize_pSmul {S : Finset (Offset d)} (x : V d L) (c : ℂ) (P : PolynomialOn d S) :
    realize (d := d) x (pSmul c P) = c • realize (d := d) x P := by
  induction P with
  | nil => simp [pSmul, realize_eq_sum_words]
  | cons t P ih =>
    simp only [pSmul, realize_eq_sum_words, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

lemma realize_pNeg {S : Finset (Offset d)} (x : V d L) (P : PolynomialOn d S) :
    realize (d := d) x (pNeg P) = -realize (d := d) x P := by
  rw [pNeg, realize_pSmul, neg_one_smul]

lemma realize_pSub {S : Finset (Offset d)} (x : V d L) (P Q : PolynomialOn d S) :
    realize (d := d) x (pSub P Q) = realize (d := d) x P - realize (d := d) x Q := by
  rw [pSub, realize_pAdd, realize_pNeg, sub_eq_add_neg]

private lemma realize_pMulTerm {S : Finset (Offset d)} (x : V d L)
    (t₁ : ℂ × List (Orbital d S × Orbital d S)) (Q : PolynomialOn d S) :
    realize (d := d) x (pMulTerm t₁ Q) =
      (t₁.1 • realizeWord (d := d) x t₁.2) * realize (d := d) x Q := by
  induction Q with
  | nil => simp [pMulTerm, realize_eq_sum_words]
  | cons t₂ Q ih =>
    simp only [pMulTerm, realize_eq_sum_words, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add, realizeWord_append, smul_mul_smul_comm]

lemma realize_pMul {S : Finset (Offset d)} (x : V d L) (P Q : PolynomialOn d S) :
    realize (d := d) x (pMul P Q) = realize (d := d) x P * realize (d := d) x Q := by
  induction P with
  | nil => simp [pMul, realize_eq_sum_words]
  | cons t₁ P ih =>
    rw [pMul, realize_pAdd, realize_pMulTerm, ih]
    simp only [realize_eq_sum_words, List.map_cons, List.sum_cons, add_mul]

lemma realize_pComm {S : Finset (Offset d)} (x : V d L) (P Q : PolynomialOn d S) :
    realize (d := d) x (pComm P Q) =
      realize (d := d) x P * realize (d := d) x Q -
        realize (d := d) x Q * realize (d := d) x P := by
  rw [pComm, realize_pSub, realize_pMul, realize_pMul]

lemma realize_pAdjoint {S : Finset (Offset d)} (x : V d L) (P : PolynomialOn d S) :
    realize (d := d) x (pAdjoint P) = LinearMap.adjoint (realize (d := d) x P) := by
  rw [← LinearMap.star_eq_adjoint]
  induction P with
  | nil => simp [pAdjoint, realize_eq_sum_words]
  | cons t P ih =>
    simp only [pAdjoint, realize_eq_sum_words, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, star_add, star_smul, realizeWord_reverse_swap]

lemma realize_pMap_shift {S₁ S₂ : Finset (Offset d)} (x : V d L) (a : Offset d)
    (f : ↥S₁ → ↥S₂) (hf : ∀ b : ↥S₁, (f b).val = a + b.val) (P : PolynomialOn d S₁) :
    realize (d := d) x (pMap f P) = realize (d := d) (place (d := d) x a) P := by
  induction P with
  | nil => simp [pMap, realize_eq_sum_words]
  | cons t P ih =>
    simp only [pMap, realize_eq_sum_words, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, realizeWord_map_shift x a f hf]

lemma realize_pMap_incl {S₁ S₂ : Finset (Offset d)} (x : V d L)
    (f : ↥S₁ → ↥S₂) (hf : ∀ b : ↥S₁, (f b).val = b.val) (P : PolynomialOn d S₁) :
    realize (d := d) x (pMap f P) = realize (d := d) x P := by
  have h0 : ∀ b : ↥S₁, (f b).val = 0 + b.val := fun b => by rw [zero_add, hf b]
  rw [realize_pMap_shift x 0 f h0, place_zero]

end PolyAlgebra

section BondOperators
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma mem_doublons_iff (z : V d L) (X : Occupation d L) :
    z ∈ doublons (d := d) X ↔ (z, (0 : Fin 2)) ∈ X ∧ (z, (1 : Fin 2)) ∈ X := by
  simp [doublons]

private lemma doubleOp_apply_doublons (z : V d L) (ψ : Vec d L) (X : Occupation d L) :
    doubleOp z ψ X = if z ∈ doublons (d := d) X then ψ X else 0 := by
  simp only [double_apply (d := d), mem_doublons_iff]

private lemma one_sub_doubleOp_apply_doublons (z : V d L) (ψ : Vec d L) (X : Occupation d L) :
    ((1 : Op d L) - doubleOp z) ψ X = if z ∈ doublons (d := d) X then 0 else ψ X := by
  rw [LinearMap.sub_apply, Module.End.one_apply, PiLp.sub_apply, doubleOp_apply_doublons]
  split_ifs <;> simp

private lemma pair_inter_eq {α : Type*} [DecidableEq α] (u v : α) (D : Finset α) :
    ({u, v} : Finset α) ∩ D =
      if u ∈ D then (if v ∈ D then {u, v} else {u})
      else (if v ∈ D then {v} else ∅) := by
  ext z
  by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;>
    by_cases hzu : z = u <;> by_cases hzv : z = v <;>
    simp [hu, hv, hzu, hzv]

lemma localDoublonProj_pair_zero {u v : V d L} (huv : u ≠ v) :
    localDoublonProj (d := d) {u, v} 0 = (1 - doubleOp u) * (1 - doubleOp v) := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [localDoublonProj_apply, Module.End.mul_apply, one_sub_doubleOp_apply_doublons,
    one_sub_doubleOp_apply_doublons, pair_inter_eq u v (doublons (d := d) X)]
  by_cases hu : u ∈ doublons (d := d) X <;> by_cases hv : v ∈ doublons (d := d) X <;>
    simp [hu, hv, Finset.card_pair huv]

lemma localDoublonProj_pair_one {u v : V d L} (huv : u ≠ v) :
    localDoublonProj (d := d) {u, v} 1 =
      doubleOp u * (1 - doubleOp v) + (1 - doubleOp u) * doubleOp v := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [localDoublonProj_apply, LinearMap.add_apply, PiLp.add_apply,
    Module.End.mul_apply, Module.End.mul_apply,
    doubleOp_apply_doublons, one_sub_doubleOp_apply_doublons,
    one_sub_doubleOp_apply_doublons, doubleOp_apply_doublons,
    pair_inter_eq u v (doublons (d := d) X)]
  by_cases hu : u ∈ doublons (d := d) X <;> by_cases hv : v ∈ doublons (d := d) X <;>
    simp [hu, hv, Finset.card_pair huv]

lemma localDoublonProj_pair_two {u v : V d L} (huv : u ≠ v) :
    localDoublonProj (d := d) {u, v} 2 = doubleOp u * doubleOp v := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [localDoublonProj_apply, Module.End.mul_apply, doubleOp_apply_doublons,
    doubleOp_apply_doublons, pair_inter_eq u v (doublons (d := d) X)]
  by_cases hu : u ∈ doublons (d := d) X <;> by_cases hv : v ∈ doublons (d := d) X <;>
    simp [hu, hv, Finset.card_pair huv]

def rawHop (u v : V d L) : Op d L :=
  -∑ σ : Fin 2, (create (u, σ) * annihilate (v, σ) + create (v, σ) * annihilate (u, σ))

private lemma rawHop_comm (u v : V d L) : rawHop (d := d) v u = rawHop (d := d) u v := by
  unfold rawHop
  congr 1
  refine Finset.sum_congr rfl fun σ _ => add_comm _ _

private lemma bondHopD_comm (u v : V d L) : bondHopD (d := d) v u = bondHopD (d := d) u v := by
  unfold bondHopD
  rw [Finset.pair_comm v u]
  exact congrArg (pinchDoublons {u, v}) (rawHop_comm u v)

lemma vZeroTerm_pair {u v : V d L} (hadj : (torusGraph d.toNat L).Adj u v) :
    vZeroTerm (d := d) {u, v} =
      localDoublonProj (d := d) {u, v} 0 * rawHop u v * localDoublonProj (d := d) {u, v} 0 +
      localDoublonProj (d := d) {u, v} 1 * rawHop u v * localDoublonProj (d := d) {u, v} 1 +
      localDoublonProj (d := d) {u, v} 2 * rawHop u v * localDoublonProj (d := d) {u, v} 2 := by
  have huv : u ≠ v := hadj.ne
  have hnu : ¬(torusGraph d.toNat L).Adj u u := (torusGraph d.toNat L).loopless.irrefl u
  have hnv : ¬(torusGraph d.toNat L).Adj v v := (torusGraph d.toNat L).loopless.irrefl v
  unfold vZeroTerm
  rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
  simp only [hnu, hnv, hadj, hadj.symm, Finset.pair_comm v u, and_self, false_and,
    ↓reduceIte, zero_add, add_zero]
  rw [bondHopD_comm u v, ← two_smul ℂ, smul_smul]
  have h2 : (((1 / 2 : ℝ) : ℂ)) * (2 : ℂ) = 1 := by push_cast; norm_num
  rw [h2, one_smul]
  unfold bondHopD pinchDoublons
  rw [Finset.card_pair huv, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

lemma hops_pair {u v : V d L} (hadj : (torusGraph d.toNat L).Adj u v) :
    hops (d := d) {u, v} = rawHop u v := by
  have huv : u ≠ v := hadj.ne
  have hnu : ¬(torusGraph d.toNat L).Adj u u := (torusGraph d.toNat L).loopless.irrefl u
  have hnv : ¬(torusGraph d.toNat L).Adj v v := (torusGraph d.toNat L).loopless.irrefl v
  unfold hops
  rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
  simp only [hnu, hnv, hadj, hadj.symm, Finset.pair_comm v u, and_self, false_and,
    ↓reduceIte, zero_add, add_zero]
  change (((1 / 2 : ℝ) : ℂ)) • (rawHop u v + rawHop v u) = rawHop u v
  rw [rawHop_comm u v, ← two_smul ℂ, smul_smul]
  have h2 : (((1 / 2 : ℝ) : ℂ)) * (2 : ℂ) = 1 := by push_cast; norm_num
  rw [h2, one_smul]

lemma plus_pair {u v : V d L} (hadj : (torusGraph d.toNat L).Adj u v) :
    plus (d := d) {u, v} =
      localDoublonProj (d := d) {u, v} 1 * rawHop u v * localDoublonProj (d := d) {u, v} 0 +
      localDoublonProj (d := d) {u, v} 2 * rawHop u v * localDoublonProj (d := d) {u, v} 1 := by
  unfold plus
  rw [Finset.card_pair hadj.ne, hops_pair hadj, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

def unitOffset (i : Fin d.toNat) : Offset d := Pi.single i 1

def bondSites (i : Fin d.toNat) : Finset (Offset d) := {0, unitOffset i}

def torusBond (i : Fin d.toNat) (x : V d L) : SetOfSites d L :=
  {x, x + Pi.single i 1}

lemma place_unitOffset (x : V d L) (i : Fin d.toNat) :
    place (d := d) x (unitOffset i) = x + Pi.single i 1 := by
  simpa [unitOffset, zero_add, place_zero] using place_unit (d := d) x 0 i

lemma image_place_bondSites (i : Fin d.toNat) (x : V d L) :
    (bondSites i).image (place (d := d) x) = torusBond (d := d) i x := by
  simp [bondSites, torusBond, place_zero, place_unitOffset]

def bondEnd0 (i : Fin d.toNat) : ↥(bondSites i) :=
  ⟨0, by simp [bondSites]⟩

def bondEnd1 (i : Fin d.toNat) : ↥(bondSites i) :=
  ⟨unitOffset i, by simp [bondSites]⟩

def pDouble {S : Finset (Offset d)} (a : ↥S) : PolynomialOn d S :=
  pMul (pGen (a, 0) (a, 0)) (pGen (a, 1) (a, 1))

def pNoDouble {S : Finset (Offset d)} (a : ↥S) : PolynomialOn d S :=
  pSub pOne (pDouble a)

lemma realize_pDouble {S : Finset (Offset d)} (x : V d L) (a : ↥S) :
    realize (d := d) x (pDouble a) = doubleOp (place (d := d) x a.val) := by
  rw [pDouble, realize_pMul, realize_pGen, realize_pGen]
  rfl

lemma realize_pNoDouble {S : Finset (Offset d)} (x : V d L) (a : ↥S) :
    realize (d := d) x (pNoDouble a) = 1 - doubleOp (place (d := d) x a.val) := by
  rw [pNoDouble, realize_pSub, realize_pOne, realize_pDouble]

def pProj0 (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pMul (pNoDouble (bondEnd0 i)) (pNoDouble (bondEnd1 i))

def pProj1 (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pAdd (pMul (pDouble (bondEnd0 i)) (pNoDouble (bondEnd1 i)))
    (pMul (pNoDouble (bondEnd0 i)) (pDouble (bondEnd1 i)))

def pProj2 (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pMul (pDouble (bondEnd0 i)) (pDouble (bondEnd1 i))

def pRawHop (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pNeg (pAdd
    (pAdd (pGen (bondEnd0 i, 0) (bondEnd1 i, 0)) (pGen (bondEnd1 i, 0) (bondEnd0 i, 0)))
    (pAdd (pGen (bondEnd0 i, 1) (bondEnd1 i, 1)) (pGen (bondEnd1 i, 1) (bondEnd0 i, 1))))

def pVZero (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pAdd
    (pAdd
      (pMul (pMul (pProj0 i) (pRawHop i)) (pProj0 i))
      (pMul (pMul (pProj1 i) (pRawHop i)) (pProj1 i)))
    (pMul (pMul (pProj2 i) (pRawHop i)) (pProj2 i))

def pPlus (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pAdd
    (pMul (pMul (pProj1 i) (pRawHop i)) (pProj0 i))
    (pMul (pMul (pProj2 i) (pRawHop i)) (pProj1 i))

def pMinus (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pAdjoint (pPlus i)

def pSecond2 (U : ℝ) (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pAdd (pVZero i) (pSmul ((U⁻¹ : ℝ) : ℂ) (pComm (pPlus i) (pMinus i)))

omit [NeZero L] in
lemma torusBond_adj (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    (torusGraph d.toNat L).Adj x (x + Pi.single i 1) := by
  refine ⟨?_, i, Or.inl rfl⟩
  intro heq
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.single_eq_same] at hi
  have h1 : ((1 : ℤ) : ZMod L) = 0 := by push_cast; linear_combination -hi
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 L).mp h1
  have habs : |(1 : ℤ)| < (L : ℤ) := by simpa using (by exact_mod_cast hL : (1 : ℤ) < L)
  have hz := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma realize_pProj0 (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pProj0 i) = localDoublonProj (d := d) (torusBond i x) 0 := by
  rw [pProj0, realize_pMul, realize_pNoDouble, realize_pNoDouble]
  simp only [bondEnd0, bondEnd1, place_zero, place_unitOffset, torusBond]
  exact (localDoublonProj_pair_zero (torusBond_adj hL i x).ne).symm

lemma realize_pProj1 (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pProj1 i) = localDoublonProj (d := d) (torusBond i x) 1 := by
  rw [pProj1, realize_pAdd, realize_pMul, realize_pMul,
    realize_pDouble, realize_pNoDouble, realize_pNoDouble, realize_pDouble]
  simp only [bondEnd0, bondEnd1, place_zero, place_unitOffset, torusBond]
  exact (localDoublonProj_pair_one (torusBond_adj hL i x).ne).symm

lemma realize_pProj2 (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pProj2 i) = localDoublonProj (d := d) (torusBond i x) 2 := by
  rw [pProj2, realize_pMul, realize_pDouble, realize_pDouble]
  simp only [bondEnd0, bondEnd1, place_zero, place_unitOffset, torusBond]
  exact (localDoublonProj_pair_two (torusBond_adj hL i x).ne).symm

lemma realize_pRawHop (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pRawHop i) = rawHop x (x + Pi.single i 1) := by
  rw [pRawHop, realize_pNeg, realize_pAdd, realize_pAdd, realize_pAdd,
    realize_pGen, realize_pGen, realize_pGen, realize_pGen]
  simp only [bondEnd0, bondEnd1, place_zero, place_unitOffset]
  unfold rawHop
  rw [Fin.sum_univ_two]

lemma realize_pVZero (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pVZero i) = vZeroTerm (d := d) (torusBond i x) := by
  rw [pVZero, realize_pAdd, realize_pAdd, realize_pMul, realize_pMul,
    realize_pMul, realize_pMul, realize_pMul, realize_pMul,
    realize_pProj0 hL, realize_pProj1 hL, realize_pProj2 hL, realize_pRawHop]
  exact (vZeroTerm_pair (torusBond_adj hL i x)).symm

lemma realize_pPlus (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pPlus i) = plus (d := d) (torusBond i x) := by
  rw [pPlus, realize_pAdd, realize_pMul, realize_pMul, realize_pMul, realize_pMul,
    realize_pProj0 hL, realize_pProj1 hL, realize_pProj2 hL, realize_pRawHop]
  exact (plus_pair (torusBond_adj hL i x)).symm

lemma realize_pMinus (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pMinus i) = minus (d := d) (torusBond i x) := by
  rw [pMinus, realize_pAdjoint, realize_pPlus hL]
  rfl

lemma realize_pSecond2 (hL : 1 < L) (U : ℝ) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pSecond2 U i) =
      vZeroTerm (d := d) (torusBond i x) +
        ((U⁻¹ : ℝ) : ℂ) •
          (plus (d := d) (torusBond i x) * minus (d := d) (torusBond i x) -
            minus (d := d) (torusBond i x) * plus (d := d) (torusBond i x)) := by
  rw [pSecond2, realize_pAdd, realize_pVZero hL, realize_pSmul, realize_pComm,
    realize_pPlus hL, realize_pMinus hL]

end BondOperators

end BeforeCut

end FixedU
