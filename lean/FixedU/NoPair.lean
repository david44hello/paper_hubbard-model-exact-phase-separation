-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Channels
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L k : ℕ} [NeZero L] {S T : SetOfSites d L}
  {ψ : Vec d L} {x : V d L}

/-- A definite single electron at x, with either spin or a superposition. -/
def SingleAt (x : V d L) (ψ : Vec d L) : Prop :=
  doubleOp x ψ = 0 ∧ emptyOp x ψ = 0

lemma single_of_saturated (hp : ψ ∈ projectedSpace (V d L))
    (hs : Perturbation.noVacancy (d := d) S ψ) (hx : x ∈ S) : SingleAt x ψ := by
  constructor
  · ext X
    rw [double_apply (d := d)]
    split
    · rename_i h
      exact hp X (fun hn => hn x h)
    · rfl
  · ext X
    rw [empty_apply (d := d)]
    split
    · rename_i h
      change ψ X = 0
      by_contra hv
      obtain ⟨i,hi⟩ := hs X hv x hx
      fin_cases i
      · exact h.1 hi
      · exact h.2 hi
    · rfl

lemma single_preserved (hs : SingleAt x ψ) (hx : x ∉ T) : SingleAt x (plus T ψ) := by
  constructor
  · rw [← Module.End.mul_apply,← ((outside_plus T).doubleOp hx).eq,Module.End.mul_apply,
      hs.1,map_zero]
  · rw [← Module.End.mul_apply,← ((outside_plus T).emptyOp hx).eq,Module.End.mul_apply,
      hs.2,map_zero]

/-- If a lowering channel acts on a doubly occupied site with no vacancy
in its support, the output has vacancy eigenvalue minus one. -/
lemma lower_no_vacancy (hv : localVacancies S ψ = 0) (k : ℕ) : lowering S k ψ = 0 := by
  have he : localVacancies S (lowering S k ψ) = -lowering S k ψ := by
    rw [← Module.End.mul_apply,vacancy_identity,LinearMap.sub_apply,Module.End.mul_apply,
        hv,map_zero,zero_sub]
  ext X
  have h := congrArg (fun v : Vec d L => v X) he
  change localVacancies S (lowering S k ψ) X = (-lowering S k ψ) X at h
  rw [localVacancies_apply,PiLp.neg_apply] at h
  have ht : (((S ∩ vacant (d := d) X).card : ℂ)+1) * lowering S k ψ X = 0 := by
    rw [add_mul,one_mul,h,neg_add_cancel]
  have hn : (((S ∩ vacant (d := d) X).card : ℂ)+1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (S ∩ vacant (d := d) X).card
  exact (mul_eq_zero.mp ht).resolve_left hn

lemma lower_right (S : SetOfSites d L) (k : ℕ) (ψ : Vec d L) :
    lowering S k (localDoublonProj (d := d) S (k+1) ψ) = lowering S k ψ := by
  rw [← Module.End.mul_apply,lowering,mul_assoc _ (localDoublonProj (d := d) S (k+1)),
    localDoublonProj_mul,ite_eq_left rfl]

lemma minus_projected (hp : ψ ∈ projectedSpace (V d L)) (S : SetOfSites d L) :
    minus S ψ = 0 := by
  rw [minus_eq,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hzero : localDoublonProj (d := d) S (k+1) ψ = 0 := by
    ext X
    rw [localDoublonProj_apply]
    split
    · rename_i h
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (h.symm ▸ Nat.succ_pos k :
        0 < (S ∩ doublons (d := d) X).card)
      exact hp X (fun hn => hn z (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2)
    · rfl
  rw [← lower_right,hzero,map_zero]

lemma two_sites_no_pair (hS : S.card ≤ 2) (hx : x ∈ S) (hs : SingleAt x ψ)
    (k : ℕ) : localVacancies S (localDoublonProj (d := d) S (k+1) ψ) = 0 := by
  ext X
  rw [localVacancies_apply,localDoublonProj_apply]
  split
  · rename_i h
    by_cases hψ : ψ X = 0
    · rw [hψ,mul_zero]; rfl
    suffices h0 : (S ∩ vacant (d := d) X).card = 0 by rw [h0,Nat.cast_zero,zero_mul]; rfl
    by_contra hne
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (h.symm ▸ Nat.succ_pos k :
      0 < (S ∩ doublons (d := d) X).card)
    obtain ⟨hyS,hyv⟩ := Finset.mem_inter.mp hy
    obtain ⟨hzS,hzd⟩ := Finset.mem_inter.mp hz
    have hye := (Finset.mem_filter.mp hyv).2
    have hze := (Finset.mem_filter.mp hzd).2
    have hxy : x ≠ y := by
      rintro rfl
      have h0 := congrArg (fun v : Vec d L => v X) hs.2
      change emptyOp x ψ X = 0 at h0
      exact hψ (by simpa only [empty_apply (d := d),ite_eq_left hye] using h0)
    have hxz : x ≠ z := by
      rintro rfl
      have h0 := congrArg (fun v : Vec d L => v X) hs.1
      change doubleOp x ψ X = 0 at h0
      exact hψ (by simpa only [double_apply (d := d),ite_eq_left hze] using h0)
    have hyz : y ≠ z := by rintro rfl; exact hye.1 hze.1
    have h3 := Finset.card_le_card (show ({x,y,z} : SetOfSites d L) ⊆ S by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hx,hyS,hzS⟩)
    simp [hxy,hxz,hyz] at h3
    omega
  · rw [mul_zero]; rfl

theorem minus_single (hS : S.card ≤ 2) (hx : x ∈ S) (hs : SingleAt x ψ) :
    minus S ψ = 0 := by
  rw [minus_eq,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ =>
    (lower_right S k ψ).symm.trans (lower_no_vacancy (two_sites_no_pair hS hx hs k) k)

end BeforeCut

end FixedU
