-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PinchCut
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P Q : Series d}
  {A B : Family d L} {U c C κ : ℝ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

lemma place_unit (x : V d L) (a : Offset d) (i : Fin d.toNat) :
    place (d := d) x (a + Pi.single i 1) = place (d := d) x a + Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [place,h,add_assoc]

lemma placed_connected (hP : Shapes P) (hn : n < L) {sh : Shape d}
    (hsh : sh ∈ P n) (x : V d L) :
    ((torusGraph d.toNat L).induce
      ((sh.sites.image (place (d := d) x)) : Set (V d L))).Connected := by
  let T := sh.sites.image (place (d := d) x)
  let G := (ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))
  let H := (torusGraph d.toNat L).induce (T : Set (V d L))
  have hi := Finset.injOn_of_card_image_eq (place_card (hP.fits n sh hsh).2 hn x)
  let f : G →g H :=
    { toFun := fun a => ⟨place (d := d) x a.1, Finset.mem_image_of_mem _ a.2⟩
      map_rel' := by
        intro a b h
        obtain ⟨hne,i,hxy⟩ := (show (ADHH.lattice d.toNat).Adj a.val b.val from h)
        refine ⟨fun he => hne (hi a.2 b.2 he),i,?_⟩
        change place (d := d) x b.val = place (d := d) x a.val + Pi.single i 1 ∨
          place (d := d) x a.val = place (d := d) x b.val + Pi.single i 1
        rcases hxy with hxy|hxy
        · left; rw [hxy,place_unit]
        · right; rw [hxy,place_unit] }
  apply SimpleGraph.Connected.map f _ (hP n sh hsh).2
  intro z
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp z.2
  exact ⟨⟨a,ha⟩,Subtype.ext he⟩

theorem support_of_agrees (hP : Shapes P) (hA : Agrees P A)
    {S : SetOfSites d L} (hn : S.card < L) (hne : A S ≠ 0) :
    ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected := by
  by_contra hf
  apply hne
  rw [hA S hn, localTerm]
  apply List.sum_eq_zero
  intro T hT
  obtain ⟨sh,hsh,rfl⟩ := List.mem_map.mp hT
  refine Finset.sum_eq_zero fun x _ => ite_eq_right fun he => hf ?_
  exact he ▸ placed_connected hP hn hsh x

theorem keep_supported (hP : Shapes P) (hQ : Shapes Q) (hA : Agrees P A)
    (hB : Agrees Q B) (hr : r < L) (S : SetOfSites d L)
    (hne : compress (d := d) (keep r (A-B) S) ≠ 0) :
    Perturbation.Supported (d := d) r S := by
  have hle : S.card ≤ r := by
    by_contra h
    exact hne (by simp [keep,h,compress])
  refine ⟨hle,?_⟩
  by_cases h : A S = 0
  · exact support_of_agrees hQ hB (hle.trans_lt hr) (by
      intro h'
      exact hne (by simp [keep,hle,h,h',compress]))
  · exact support_of_agrees hP hA (hle.trans_lt hr) h

theorem Dressed.remainder_symmetric (hd : Dressed Y A B U c C κ n)
    (r : ℕ) (S : SetOfSites d L) :
    (compress (d := d) (keep r (A - second d L U) S)).IsSymmetric := by
  apply compress_symm
  unfold keep
  split
  · exact (hd.terms.2.2.1 S).sub (second_symm d L U S)
  · exact LinearMap.IsSymmetric.zero

end BeforeCut

end FixedU
