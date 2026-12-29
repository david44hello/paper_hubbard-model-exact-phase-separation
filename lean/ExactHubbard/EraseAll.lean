-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
public import ExactHubbard.Removal
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

private lemma doubleOp_eq_self_of_fixed_doublons
    (x : V d L) (B : SetOfSites d L) (φ : Vec d L)
    (hφ : ∀ X, φ X ≠ 0 → doublons (d := d) X = insert x B) :
    doubleOp x φ = φ := by
  ext X
  rw [double_apply (d := d)]
  by_cases hX : φ X = 0
  · simp [hX]
  · have hm : x ∈ doublons (d := d) X := by
      rw [hφ X hX]
      exact Finset.mem_insert_self _ _
    have hxX : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X := by
      simpa [FixedU.doublons] using hm
    simp [hxX]

private lemma annihilate_down_fixed_doublons
    (x : V d L) (B : SetOfSites d L) (hx : x ∉ B)
    (φ : Vec d L)
    (hφ : ∀ X, φ X ≠ 0 → doublons (d := d) X = insert x B) :
    ‖annihilate (x, (1 : Fin 2)) φ‖ ^ 2 = ‖φ‖ ^ 2 ∧
      ∀ X, (annihilate (x, (1 : Fin 2)) φ) X ≠ 0 →
        doublons (d := d) X = B := by
  have hdouble : doubleOp x φ = φ :=
    doubleOp_eq_self_of_fixed_doublons x B φ hφ
  have hremove : removeDown x φ = annihilate (x, (1 : Fin 2)) φ := by
    change annihilate (x, (1 : Fin 2)) (doubleOp x φ) =
      annihilate (x, (1 : Fin 2)) φ
    rw [hdouble]
  have hnorm : ‖removeDown x φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    simpa [Remove.rest, hdouble] using Remove.mass (d := d) x φ
  have hsupp :
      ∀ X, (removeDown x φ) X ≠ 0 → doublons (d := d) X = B := by
    intro X hX
    have hxX : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∉ X := by
      by_contra h
      apply hX
      simp [removeDown_apply, h]
    have hinput : φ (insert (x, (1 : Fin 2)) X) ≠ 0 := by
      intro hzero
      apply hX
      simp [removeDown_apply, hzero]
    have hset :
        insert x (FixedU.doublons (d := d) X) = insert x B := by
      rw [← doublons_insert_down hxX.1 hxX.2]
      exact hφ _ hinput
    have hxD : x ∉ FixedU.doublons (d := d) X := by
      simp [FixedU.doublons, hxX.2]
    apply Finset.ext
    intro y
    by_cases hyx : y = x
    · subst y
      simp [hxD, hx]
    · simpa only [Finset.mem_insert, hyx, false_or] using
        (Finset.ext_iff.mp hset y)
  constructor
  · simpa only [hremove] using hnorm
  · simpa only [hremove] using hsupp

private lemma projected_of_doublons_empty
    (φ : Vec d L)
    (hφ : ∀ X, φ X ≠ 0 → doublons (d := d) X = ∅) :
    φ ∈ projectedSpace (V d L) := by
  intro X hX
  by_contra hne
  apply hX
  intro x hx
  have hxD : x ∈ FixedU.doublons (d := d) X := by
    simpa [FixedU.doublons] using hx
  rw [hφ X hne] at hxD
  exact Finset.notMem_empty x hxD

lemma erase_list_fixed_doublons :
    ∀ (l : List (V d L)) (_ : l.Nodup)
      (B : SetOfSites d L) (_ : ∀ x ∈ l, x ∉ B)
      (φ : Vec d L)
      (_ : ∀ X, φ X ≠ 0 → doublons (d := d) X = l.toFinset ∪ B),
      ‖(l.map fun x => annihilate (x, (1 : Fin 2))).prod φ‖ ^ 2 =
          ‖φ‖ ^ 2 ∧
        ∀ X, ((l.map fun x => annihilate (x, (1 : Fin 2))).prod φ) X ≠ 0 →
          doublons (d := d) X = B := by
  intro l
  induction l with
  | nil =>
      intro hl B hB φ hφ
      constructor
      · rfl
      · intro X hX
        simpa using hφ X hX
  | cons x l ih =>
      intro hl B hB φ hφ
      have hxl : x ∉ l := (List.nodup_cons.mp hl).1
      have hnl : l.Nodup := (List.nodup_cons.mp hl).2
      have hxB : x ∉ B := hB x (by simp)
      have htail : ∀ y ∈ l, y ∉ insert x B := by
        intro y hy hyI
        rcases Finset.mem_insert.mp hyI with hyx | hyB
        · subst y
          exact hxl hy
        · exact hB y (by
            simp only [List.mem_cons]
            exact Or.inr hy) hyB
      have hφ' :
          ∀ X, φ X ≠ 0 →
            doublons (d := d) X = l.toFinset ∪ insert x B := by
        intro X hX
        calc
          doublons (d := d) X = (x :: l).toFinset ∪ B := hφ X hX
          _ = l.toFinset ∪ insert x B := by
            ext y
            simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
            tauto
      have ht := ih hnl (insert x B) htail φ hφ'
      let χ : Vec d L :=
        (l.map fun y => annihilate (y, (1 : Fin 2))).prod φ
      have hχ : ∀ X, χ X ≠ 0 → doublons (d := d) X = insert x B := ht.2
      obtain ⟨hnorm, hsupp⟩ :=
        annihilate_down_fixed_doublons x B hxB χ hχ
      change ‖annihilate (x, (1 : Fin 2)) χ‖ ^ 2 = ‖φ‖ ^ 2 ∧
        ∀ X, (annihilate (x, (1 : Fin 2)) χ) X ≠ 0 →
          doublons (d := d) X = B
      exact ⟨hnorm.trans ht.1, hsupp⟩

private lemma doublon_sector_support
    (ψ : Vec d L) (A : SetOfSites d L) :
    ∀ X,
      ExactHubbard.weighted (d := d)
        (fun Y => if doublons (d := d) Y = A then 1 else 0) ψ X ≠ 0 →
        doublons (d := d) X = A := by
  intro X hX
  by_contra h
  apply hX
  simp [ExactHubbard.weighted, h]

lemma eraseBranch_facts
    (ψ : Vec d L) (A : SetOfSites d L) :
    ‖Ensemble.eraseBranch (d := d) ψ A‖ ^ 2 =
        ‖ExactHubbard.weighted (d := d)
          (fun X => if doublons (d := d) X = A then 1 else 0) ψ‖ ^ 2 ∧
      ∀ X, Ensemble.eraseBranch (d := d) ψ A X ≠ 0 →
        doublons (d := d) X = ∅ := by
  have h :=
    erase_list_fixed_doublons A.toList A.nodup_toList ∅
      (by
        intro x hx
        simp)
      (ExactHubbard.weighted (d := d)
        (fun X => if doublons (d := d) X = A then 1 else 0) ψ)
      (by
        intro X hX
        simpa using doublon_sector_support ψ A X hX)
  simpa only [Ensemble.eraseBranch] using h

private lemma doublon_sectors_norm_sq (ψ : Vec d L) :
    (∑ A : SetOfSites d L,
      ‖ExactHubbard.weighted (d := d)
        (fun X => if doublons (d := d) X = A then 1 else 0) ψ‖ ^ 2) =
      ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X hX
  rw [Finset.sum_eq_single (doublons (d := d) X)]
  · simp [ExactHubbard.weighted]
  · intro A hA hne
    simp [ExactHubbard.weighted, Ne.symm hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem erase_sum (ψ : Vec d L) :
    (∑ A : SetOfSites d L, ‖Ensemble.eraseBranch (d := d) ψ A‖^2) = ‖ψ‖^2 := by
  calc
    (∑ A : SetOfSites d L, ‖Ensemble.eraseBranch (d := d) ψ A‖ ^ 2) =
        ∑ A : SetOfSites d L,
          ‖ExactHubbard.weighted (d := d)
            (fun X => if doublons (d := d) X = A then 1 else 0) ψ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro A hA
      exact (eraseBranch_facts ψ A).1
    _ = ‖ψ‖ ^ 2 := doublon_sectors_norm_sq ψ

theorem erase_projected (ψ : Vec d L) (A : SetOfSites d L) :
    Ensemble.eraseBranch (d := d) ψ A ∈ projectedSpace (V d L) := by
  exact projected_of_doublons_empty
    (Ensemble.eraseBranch (d := d) ψ A) (eraseBranch_facts ψ A).2

theorem recorded_exists (f : Ensemble d L) :
    ∃ n : ℕ, ∃ r : Recorded d L n, f.RecordedBy r := by
  let e :
      Fin (Fintype.card (Fin f.n × SetOfSites d L)) ≃
        (Fin f.n × SetOfSites d L) :=
    (Fintype.equivFin (Fin f.n × SetOfSites d L)).symm
  refine ⟨Fintype.card (Fin f.n × SetOfSites d L),
    { ψ := fun i =>
        Ensemble.eraseBranch (d := d) (f.v (e i).1) (e i).2
      projected := fun i => erase_projected (f.v (e i).1) (e i).2
      unit := ?_ }, ?_⟩
  · calc
      (∑ i : Fin (Fintype.card (Fin f.n × SetOfSites d L)),
          ‖Ensemble.eraseBranch (d := d) (f.v (e i).1) (e i).2‖ ^ 2) =
          ∑ z : Fin f.n × SetOfSites d L,
            ‖Ensemble.eraseBranch (d := d) (f.v z.1) z.2‖ ^ 2 :=
        Equiv.sum_comp e
          (fun z : Fin f.n × SetOfSites d L =>
            ‖Ensemble.eraseBranch (d := d) (f.v z.1) z.2‖ ^ 2)
      _ = ∑ i : Fin f.n, ∑ A : SetOfSites d L,
          ‖Ensemble.eraseBranch (d := d) (f.v i) A‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin f.n, ‖f.v i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact erase_sum (f.v i)
      _ = 1 := f.unit
  · exact ⟨e, fun i => rfl⟩

end ExactHubbard.Leaf
