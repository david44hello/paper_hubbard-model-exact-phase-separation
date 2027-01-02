-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripBudget
public import WeakExchange.WhitneyGrid
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Whitney
variable {L : ℕ} [NeZero L] {m : ℕ} {U : ℝ}

def border (A : SetOfSites d L) := rim d A ∪ rim d Aᶜ

def zone (A : SetOfSites d L) (m : ℕ) := thicken d (m:ℝ) (border (d := d) A)

def tent (A : SetOfSites d L) (m : ℕ) (x : V d L) :=
  (border (d := d) A).sup fun z => m - torusMaxDist x z

variable (A : SetOfSites d L)

lemma tent_rim {x : V d L} (hx : x ∈ border (d := d) A) :
    tent (d := d) A m x = m := by
  apply le_antisymm (Finset.sup_le fun _ _ => Nat.sub_le _ _)
  have h := Finset.le_sup (f := fun z => m - torusMaxDist x z) hx
  simpa only [torusMaxDist_self,Nat.sub_zero] using h

lemma mem_zone (x : V d L) :
    x ∈ zone (d := d) A m ↔ ∃ z ∈ border (d := d) A, torusMaxDist x z ≤ m := by
  simp [zone,WeakExchange.thicken]

lemma tent_zero {x : V d L} (hx : x ∉ zone (d := d) A m) : tent (d := d) A m x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro z hz
  exact Nat.sub_eq_zero_of_le (le_of_not_ge fun h => hx ((mem_zone _ _).mpr ⟨z,hz,h⟩)) |>.le

lemma tent_step {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y) :
    tent (d := d) A m x ≤ tent (d := d) A m y + 1 := by
  apply Finset.sup_le
  intro z hz
  have h : m - torusMaxDist y z ≤ tent (d := d) A m y :=
    Finset.le_sup (f := fun z => m-torusMaxDist y z) hz
  have he := Whitney.torusMaxDist_triangle y x z
  rw [torusMaxDist_of_adj ha.symm] at he
  omega

def angle (A : SetOfSites d L) (m : ℕ) (x : V d L) :=
  Real.pi / 2 * (tent (d := d) A m x:ℝ) / m

lemma angle_grad (hr : 0 < polaronR d U) (hm : polaronR d U ≤ m)
    {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y) :
    polaronR d U ^ 2 * (angle (d := d) A m x - angle (d := d) A m y)^2 ≤ 16 := by
  have hm' := hr.trans_le hm
  have ha' : |(tent (d := d) A m x:ℝ) - tent (d := d) A m y| ≤ 1 := by
    have h₁ : (tent (d := d) A m x:ℝ) ≤ tent (d := d) A m y + 1 := by
      exact_mod_cast tent_step A ha (m := m)
    have h₂ : (tent (d := d) A m y:ℝ) ≤ tent (d := d) A m x + 1 := by
      exact_mod_cast tent_step A ha.symm (m := m)
    rw [abs_le]; constructor <;> linarith
  have hb : |angle (d := d) A m x - angle (d := d) A m y| ≤ 4 / (m:ℝ) := by
    rw [angle,angle,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hm',
      abs_of_pos (half_pos Real.pi_pos)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right
      (half_pos Real.pi_pos).le ha').trans (by linarith [Real.pi_le_four])) hm'.le
  have hc : |polaronR d U * (angle (d := d) A m x - angle (d := d) A m y)| ≤ 4 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul hm hb (abs_nonneg _) hm'.le).trans_eq (mul_div_cancel₀ _ hm'.ne')
  simpa only [sq_abs,mul_pow,show (4:ℝ)^2 = 16 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) hc 2

lemma zone_mono {m n : ℕ} (hm : m ≤ n) :
    zone (d := d) A m ⊆ zone (d := d) A n := by
  intro x hx
  obtain ⟨z,hz,h⟩ := (mem_zone A x).mp hx
  exact (mem_zone A x).mpr ⟨z,hz,h.trans hm⟩

lemma zone_step {x y : V d L} (hx : x ∈ zone (d := d) A m)
    (ha : (torusGraph d.toNat L).Adj x y) : y ∈ zone (d := d) A (m+1) := by
  obtain ⟨z,hz,h⟩ := (mem_zone A x).mp hx
  have ht := Whitney.torusMaxDist_triangle y x z
  rw [torusMaxDist_of_adj ha.symm] at ht
  exact (mem_zone A y).mpr ⟨z,hz,by omega⟩

lemma zone_support (S : SetOfSites d L) (hs : S.card ≤ 3)
    (hc : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)
    (hd : ¬ Disjoint S (zone (d := d) A m)) : S ⊆ zone (d := d) A (m+2) := by
  obtain ⟨x,hx,h⟩ := Finset.not_disjoint_iff.mp hd
  intro y hy
  have ht := connected_small _ hs hc hx hy
  rw [twoStep,Finset.mem_insert,Finset.mem_union] at ht
  rcases ht with rfl|ha|ha
  · exact zone_mono A (by omega) h
  · exact zone_mono A (Nat.le_succ _) (zone_step A h (by simpa using ha))
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp ha
  exact zone_step A (zone_step A h (y := z) (by simpa using hz)) (by simpa using ha)

def clear (hu : 0 < U) : Strip d L U where
  S := zone (d := d) A ⌈polaronR d U⌉₊
  B := zone (d := d) A (⌈polaronR d U⌉₊ + 2)
  θ := angle (d := d) A ⌈polaronR d U⌉₊
  zero := fun _ h => by rw [angle,tent_zero A h]; simp
  gradient := fun _ _ h => angle_grad A (polaronR_pos d hu) (Nat.le_ceil _) h
  sub := zone_mono A (by omega)
  near := fun _ hx _ ha => zone_mono A (Nat.le_succ _) (zone_step A hx ha)
  support := zone_support A

lemma clear_value (hu : 0 < U) {x : V d L} (hx : x ∈ border (d := d) A) :
    (clear A hu).θ x = Real.pi / 2 := by
  have hp := (polaronR_pos d hu).trans_le (Nat.le_ceil (polaronR d U))
  change angle (d := d) A ⌈polaronR d U⌉₊ x = _
  rw [angle,tent_rim A hx,mul_div_cancel_right₀ _ hp.ne']

end ExactHubbard.Join
