-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WordSpan
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

/-- A connected lattice support whose image misses a residue in each
coordinate has no identifications in the torus. -/
lemma injective_small_image {S : Finset (Offset d)}
    (hc : ((ADHH.lattice d.toNat).induce (S : Set (Offset d))).Connected)
    (x : V d L) (hl : (S.image (place (d := d) x)).card < L) :
    Set.InjOn (place (d := d) x) S := by
  intro a ha b hb hab
  funext j
  let F := S.image (place (d := d) x)
  have hm : ∃ y : ZMod L, y ∉ F.image (fun z => z j) := by
    by_contra! h
    have he : Finset.univ ⊆ F.image (fun z => z j) := fun z _ => h z
    have hh := (Finset.card_le_card he).trans Finset.card_image_le
    rw [Finset.card_univ,ZMod.card] at hh
    exact hl.not_ge hh
  obtain ⟨y,hy⟩ := hm
  let atj := fun z : Offset d => place (d := d) x z j - y
  have hpos (z : ↥(S : Set (Offset d))) : 0 < (atj z.val).val := by
    apply Nat.pos_of_ne_zero
    intro he
    have hz := sub_eq_zero.mp (show place (d := d) x z.val j - y = 0 from
      by simpa [he] using (ZMod.natCast_zmod_val (atj z.val)).symm)
    exact hy (Finset.mem_image.mpr
      ⟨_,Finset.mem_image_of_mem _ z.property,hz⟩)
  let K (z : ↥(S : Set (Offset d))) := z.val j - ((atj z.val).val : ℤ)
  have hadj (s t : ↥(S : Set (Offset d)))
      (h : ((ADHH.lattice d.toNat).induce (S : Set (Offset d))).Adj s t) : K s = K t := by
    have hz : ((K s - K t : ℤ) : ZMod L) = 0 := by
      unfold K
      rw [Int.cast_sub,Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      unfold atj place
      ring
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hz
    have hd := abs_le.mp (lattice_adj (d := d) (x := s.val) (y := t.val) h j)
    have h1 := hpos s
    have h2 := hpos t
    have h3 := ZMod.val_lt (atj s.val)
    have h4 := ZMod.val_lt (atj t.val)
    have hs : |K s-K t| < (L:ℤ) := by
      rw [abs_lt]
      unfold K
      omega
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd he hs)
  have hall {s t : ↥(S : Set (Offset d))}
      (p : ((ADHH.lattice d.toNat).induce (S : Set (Offset d))).Walk s t) : K s = K t := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨p,_⟩ := hc.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  have hk := hall p
  change a j - ((atj a).val:ℤ) = b j - ((atj b).val:ℤ) at hk
  have ht : atj a = atj b := by unfold atj;rw [hab]
  rw [ht] at hk
  omega

lemma connected_shift {S : Finset (Offset d)}
    (hc : ((ADHH.lattice d.toNat).induce (S : Set (Offset d))).Connected) (a : Offset d) :
    ((ADHH.lattice d.toNat).induce ((shiftSites a S) : Set (Offset d))).Connected := by
  let G := (ADHH.lattice d.toNat).induce (S : Set (Offset d))
  let H := (ADHH.lattice d.toNat).induce ((shiftSites a S) : Set (Offset d))
  let f : G →g H :=
    { toFun := shiftPoint a S
      map_rel' := by
        intro x y h
        obtain ⟨hne,j,h⟩ := (show (ADHH.lattice d.toNat).Adj x.val y.val from h)
        exact ⟨fun he => hne (add_left_cancel he),j,by
          change a + y.val = a + x.val + Pi.single j 1 ∨ a + x.val = a + y.val + Pi.single j 1
          simpa [add_assoc] using (h.imp (congrArg (a + ·)) (congrArg (a + ·)))⟩ }
  apply SimpleGraph.Connected.map f _ hc
  intro z
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp z.property
  exact ⟨⟨b,hb⟩,Subtype.ext he⟩

end BeforeCut

end FixedU
