-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SwapEval
public import FixedU.Locality
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Swap

variable {d : Dim} {L : ℕ} [NeZero L]

def sites (A : SetOfSites d L) : Occupation d L := A ×ˢ Finset.univ

omit [NeZero L] in
lemma sites_mem (A : SetOfSites d L) (x : V d L) (σ : Fin 2) :
    (x,σ) ∈ sites (d := d) A ↔ x ∈ A := by simp [sites]

def Filled (A : SetOfSites d L) (X : Occupation d L) : Prop :=
  ∀ x ∈ A, ∃ i, (x,i) ∈ X

theorem full_iff (X : Occupation d L) (hx : NoDouble X) :
    Filled (d := d) Finset.univ X ↔ X.card = torusSites d L := by
  -- Count the electrons directly in the occupation basis.
  have he : Fintype.card (V d L) = (vacant (d := d) X).card + X.card := by
    have hempty : doublons (d := d) X = ∅ := by ext x; simp [doublons,hx x]
    have ha := missing_formula (d := d) Finset.univ X
    simp only [missing,Finset.card_univ,Finset.mem_univ,Finset.filter_true,hempty,
      Finset.inter_empty,Finset.card_empty,Nat.cast_zero,sub_zero] at ha
    exact_mod_cast (sub_eq_iff_eq_add.mp ha)
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  constructor
  · intro hf
    have hv : vacant (d := d) X = ∅ := by
      ext x
      obtain ⟨i,hi⟩ := hf x (Finset.mem_univ _)
      simp only [vacant,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro hh
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact hh.1 hi
      · exact hh.2 hi
    rw [hv,Finset.card_empty] at he
    omega
  · intro hcard x _
    by_contra! hem
    have hm : x ∈ vacant (d := d) X := by simp [vacant,hem]
    have ht := Finset.card_pos.mpr ⟨x,hm⟩
    omega

lemma filled_of_mem {φ : Vec d L} (hφ : φ ∈ sectorP d L 0)
    {X : Occupation d L} (hx : φ X ≠ 0) : Filled (d := d) Finset.univ X :=
  (full_iff (d := d) X (by by_contra h; exact hx (hφ.1 X h))).mpr
    (by by_contra h; exact hx (hφ.2 X (by simpa using h)))

lemma splice_mem (A : SetOfSites d L) (g : Occupation d L → ℝ) {ψ φ : Vec d L}
    (hp : ψ ∈ projectedSpace (V d L)) (hA : Perturbation.noVacancy (d := d) A ψ)
    (hφ : φ ∈ sectorP d L 0) (Y : Occupation d L) :
    splice (sites (d := d) A) g ψ φ Y ∈ sectorP d L 0 := by
  let P := sites (d := d) A
  have hs (X : Occupation d L) (hx : splice P g ψ φ Y X ≠ 0) :
      NoDouble X ∧ Filled (d := d) Finset.univ X := by
    have h1 : ψ (patch P X Y) ≠ 0 := fun h => hx (by simp [splice,h])
    have h2 : φ (patch P Y X) ≠ 0 := fun h => hx (by simp [splice,h])
    have hd1 : NoDouble (patch P X Y) := by by_contra h; exact h1 (hp _ h)
    have hd2 : NoDouble (patch P Y X) := by by_contra h; exact h2 (hφ.1 _ h)
    constructor
    · intro x
      by_cases hm : x ∈ A
      · simpa [P,patch_mem,sites_mem,hm] using hd1 x
      · simpa [P,patch_mem,sites_mem,hm] using hd2 x
    · intro x _
      by_cases hm : x ∈ A
      · simpa [P,patch_mem,sites_mem,hm] using hA _ h1 x hm
      · simpa [P,patch_mem,sites_mem,hm] using filled_of_mem hφ h2 x (Finset.mem_univ _)
  constructor
  · intro X hx
    by_contra hn
    exact hx (hs X hn).1
  · intro X hx
    by_contra hn
    exact hx (by simpa using (full_iff (d := d) X (hs X hn).1).mp (hs X hn).2)

variable {P : Occupation d L} {g : Occupation d L → ℝ} {s : SignRule (V d L × Fin 2)}

lemma singlet_natural (hs : LocalSigns P s) (hg : Gauge s g)
    (x y : V d L) (hx : ∀ i, (x,i) ∈ P) (hy : ∀ i, (y,i) ∈ P) :
    Natural P g (singletOp x y) := by
  have c (z : V d L) (hz : ∀ i, (z,i) ∈ P) : Natural P g (singleOp z) := by
    have hn : Natural P g (siteNumber z) := Natural.sumOn _ _ fun i _ => bilinear hs hg (hz i) (hz i)
    rw [singleOp,show (2 : Op d L) = 1 + 1 from one_add_one_eq_two.symm]
    exact hn.mul (((Natural.one P g).add (Natural.one P g)).sub hn)
  have spin (z : V d L) (hz : ∀ i, (z,i) ∈ P) (a : Fin 3) : Natural P g (spinOp a z) := by
    unfold spinOp
    apply Natural.sumOn
    intro i _
    apply Natural.sumOn
    exact fun j _ => (bilinear hs hg (hz i) (hz j)).smul _
  unfold singletOp
  exact (((c x hx).mul (c y hy)).smul _).sub
    (Natural.sumOn _ _ fun a _ => (spin x hx a).mul (spin y hy a))

theorem local_natural (hs : LocalSigns P s) (hg : Gauge s g)
    (S : SetOfSites d L) (hS : ∀ x ∈ S, ∀ i, (x,i) ∈ P) (p : Recipe d) :
    Natural P g (localTerm p S) := by
  unfold localTerm
  apply Natural.sum
  intro W hW
  obtain ⟨sh,_,rfl⟩ := List.mem_map.mp hW
  apply Natural.sumOn
  intro x _
  split
  · rename_i h
    unfold realize
    dsimp only
    apply Natural.sum
    intro T hT
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hT
    apply Natural.smul
    apply Natural.prod
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bilinear hs hg
      (hS _ (by rw [←h]; exact Finset.mem_image_of_mem _ i.1.1.property) _)
      (hS _ (by rw [←h]; exact Finset.mem_image_of_mem _ i.2.1.property) _)
  · exact Natural.zero _ _

end Swap

end FixedU
