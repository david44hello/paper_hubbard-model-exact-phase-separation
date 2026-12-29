-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LiftSupport
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
namespace Fuse
variable {d : Dim} {L n : ℕ} [NeZero L] {P Q : Shape d} {a b : Offset d}

def good (P : Shape d) : Prop :=
  ((ADHH.lattice d.toNat).induce (P.sites : Set (Offset d))).Connected

def offsets (P Q : Shape d) : Finset (Offset d) :=
  (P.sites ×ˢ Q.sites).image (fun z => z.1-z.2)

def sites (P Q : Shape d) (a : Offset d) := P.sites ∪ shiftSites a Q.sites

def bond (P Q : Shape d) (a : Offset d) : Shape d :=
  let left : ↥P.sites → ↥(sites P Q a) := fun x =>
    ⟨_,Finset.mem_union_left _ x.property⟩
  let right : ↥Q.sites → ↥(sites P Q a) := fun x =>
    ⟨a+x.val,Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property)⟩
  ⟨sites P Q a,pComm (pMap left P.words) (pMap right Q.words)⟩

lemma mem_offset (h : a ∈ offsets P Q) :
    ∃ y ∈ Q.sites, a+y ∈ P.sites := by
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  exact ⟨y,hy,by simp [hx]⟩

lemma connected (hp : good P) (hq : good Q) (h : a ∈ offsets P Q) :
    ((ADHH.lattice d.toNat).induce (sites P Q a : Set (Offset d))).Connected := by
  rw [sites,Finset.coe_union]
  obtain ⟨y,hy,hxy⟩ := mem_offset h
  exact SimpleGraph.induce_union_connected hp.preconnected (connected_shift hq a).preconnected
    ⟨a+y,hxy,Finset.mem_image_of_mem _ hy⟩

def grading (P Q : Shape d) (n : ℕ) : Finset (Offset d) :=
  (offsets P Q).filter fun a => (sites P Q a).card = n

def pairs (P Q : Shape d) (n : ℕ) : Recipe d :=
  (grading P Q n).toList.map (bond P Q)

lemma pairs_grade (hp : good P) (hq : good Q) (n : ℕ) : OnGrade n (pairs P Q n) := by
  intro sh hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  obtain ⟨h,he⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
  exact ⟨he,connected hp hq h⟩

def footprint (P : Shape d) (x : V d L) := P.sites.image (place (d := d) x)

lemma footprint_pair (P Q : Shape d) (a : Offset d) (x : V d L) :
    footprint (bond P Q a) x = footprint P x ∪ footprint Q (place (d := d) x a) := by
  change (sites P Q a).image (place (d := d) x) = _
  rw [sites,Finset.image_union,image_place_shiftSites]
  rfl

lemma nonempty (h : a ∈ offsets P Q) (x : V d L) :
    (footprint P x ∩ footprint Q (place (d := d) x a)).Nonempty := by
  obtain ⟨y,hy,hy'⟩ := mem_offset h
  exact ⟨place (d := d) x (a+y),Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem _ hy',Finset.mem_image.mpr ⟨_,hy,(place_add x a y).symm⟩⟩⟩

lemma realize_pair (P Q : Shape d) (a : Offset d) (x : V d L) :
    let X := realize (d := d) x P.words
    let Y := realize (d := d) (place (d := d) x a) Q.words
    realize (d := d) x (bond P Q a).words = X*Y-Y*X := by
  dsimp only [bond]
  rw [realize_pComm,realize_pMap_incl _ _ (by intro; rfl),realize_pMap_shift _ a _ (by intro; rfl)]

lemma relative {x y : V d L} (hp : good P) (hq : good Q)
    (h : (footprint P x ∩ footprint Q y).Nonempty)
    (hl : (footprint P x ∪ footprint Q y).card < L) :
    ∃ a ∈ grading P Q (footprint P x ∪ footprint Q y).card, place (d := d) x a = y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
  obtain ⟨p,hp',he⟩ := Finset.mem_image.mp h1
  obtain ⟨q,hq',he'⟩ := Finset.mem_image.mp h2
  let a := p-q
  have ha : a ∈ offsets P Q :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp',hq'⟩,rfl⟩
  have hxy : place (d := d) x a = y := by
    funext j
    have h' := congrFun (he.trans he'.symm) j
    simp only [place,a,Pi.sub_apply,Int.cast_sub] at h' ⊢
    linear_combination h'
  have hf : (sites P Q a).image (place (d := d) x) = footprint P x ∪ footprint Q y :=
    (footprint_pair P Q a x).trans (by rw [hxy])
  have hi := injective_small_image (connected hp hq ha) x (by rw [hf];exact hl)
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,by rw [← hf,Finset.card_image_of_injOn hi]⟩,hxy⟩

lemma unique {x : V d L} (ha : a ∈ grading P Q n) (hb : b ∈ grading P Q n)
    (hp : good P) (hq : good Q) (hn : n < L) (he : place (d := d) x a = place (d := d) x b) :
    a = b := by
  obtain ⟨ha',hsize⟩ := Finset.mem_filter.mp ha
  obtain ⟨y,hy,hy'⟩ := mem_offset (Finset.mem_filter.mp hb).1
  have hi := injective_small_image (connected hp hq ha') x
    (Finset.card_image_le.trans_lt (hsize.trans_lt hn))
  suffices a + y = b + y from add_right_cancel this
  exact hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
    (Finset.mem_union_left _ hy') (by rw [place_add,place_add,he])

end Fuse
end BeforeCut

end FixedU
