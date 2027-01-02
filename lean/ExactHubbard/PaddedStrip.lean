-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NetEnergy
public import WeakExchange.NearSurfaceProb
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U : ℝ} {m : ℕ} {x y : V d L}
    (A : SetOfSites d L)

def around (A : SetOfSites d L) (m : ℕ) := thicken d (m:ℝ) A

lemma around_iff (x : V d L) :
    x ∈ around (d := d) A m ↔ ∃ z ∈ A, torusMaxDist x z ≤ m := by
  simp [around,WeakExchange.thicken]

lemma around_mono {n : ℕ} (h : m ≤ n) :
    around (d := d) A m ⊆ around (d := d) A n :=
  NearSurface.thicken_mono (Nat.cast_le.mpr h) _

lemma around_step (hx : x ∈ around (d := d) A m)
    (ha : (torusGraph d.toNat L).Adj x y) : y ∈ around (d := d) A (m+1) := by
  obtain ⟨z,hz,h⟩ := (around_iff A x).mp hx
  have ht := Whitney.torusMaxDist_triangle y x z
  rw [Whitney.torusMaxDist_of_adj ha.symm] at ht
  exact (around_iff A y).mpr ⟨z,hz,by omega⟩

lemma around_two (hx : x ∈ around (d := d) A m)
    (ht : y ∈ twoStep (torusGraph d.toNat L) x) :
    y ∈ around (d := d) A (m+2) := by
  rw [twoStep,Finset.mem_insert,Finset.mem_union] at ht
  rcases ht with rfl|ha|ha
  · exact around_mono A (by omega) hx
  · exact around_mono A (Nat.le_succ _) (around_step A hx (by simpa using ha))
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp ha
  exact around_step A (around_step A hx (y := z) (by simpa using hz)) (by simpa using ha)

def ramp (A : SetOfSites d L) (m : ℕ) (x : V d L) :=
  min m (A.sup fun z => 2*m - torusMaxDist x z)

lemma ramp_one (hx : x ∈ around (d := d) A m) : ramp (d := d) A m x = m := by
  obtain ⟨z,hz,h⟩ := (around_iff A x).mp hx
  exact min_eq_left ((by omega : m ≤ 2*m - torusMaxDist x z).trans
    (Finset.le_sup (f := fun a => 2*m-torusMaxDist x a) hz))

lemma ramp_zero (hx : x ∉ around (d := d) A (2*m)) : ramp (d := d) A m x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply le_trans (min_le_right _ _)
  apply Finset.sup_le
  intro z hz
  have hh : ¬torusMaxDist x z ≤ 2*m := fun h => hx ((around_iff A x).mpr ⟨z,hz,h⟩)
  omega

lemma ramp_step (ha : (torusGraph d.toNat L).Adj x y) :
    ramp (d := d) A m x ≤ ramp (d := d) A m y + 1 := by
  have hh : (A.sup fun z => 2*m - torusMaxDist x z) ≤
      (A.sup fun z => 2*m - torusMaxDist y z) + 1 := by
    refine Finset.sup_le fun z hz => ?_
    have h : 2*m - torusMaxDist y z ≤ (A.sup fun a => 2*m - torusMaxDist y a) :=
      Finset.le_sup (f := fun a => 2*m-torusMaxDist y a) hz
    have he := Whitney.torusMaxDist_triangle y x z
    rw [Whitney.torusMaxDist_of_adj ha.symm] at he
    exact le_trans (by omega : 2*m - torusMaxDist x z ≤ 2*m - torusMaxDist y z + 1)
      (Nat.add_le_add_right h 1)
  unfold ramp
  omega

def turn (A : SetOfSites d L) (m : ℕ) (x : V d L) :=
  Real.pi / 2 * (ramp (d := d) A m x:ℝ) / m

lemma turn_grad (hr : 0 < polaronR d U) (hm : polaronR d U ≤ m)
    (ha : (torusGraph d.toNat L).Adj x y) :
    polaronR d U ^ 2 * (turn (d := d) A m x - turn (d := d) A m y)^2 ≤ 16 := by
  have hm' := hr.trans_le hm
  have ha' : |(ramp (d := d) A m x:ℝ) - ramp (d := d) A m y| ≤ 1 := by
    have h₁ : (ramp (d := d) A m x:ℝ) ≤ ramp (d := d) A m y + 1 := by
      exact_mod_cast ramp_step A ha (m := m)
    have h₂ : (ramp (d := d) A m y:ℝ) ≤ ramp (d := d) A m x + 1 := by
      exact_mod_cast ramp_step A ha.symm (m := m)
    rw [abs_le]; constructor <;> linarith
  have hb : |turn (d := d) A m x - turn (d := d) A m y| ≤ 4 / (m:ℝ) := by
    rw [turn,turn,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hm',
      abs_of_pos (half_pos Real.pi_pos)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right
      (half_pos Real.pi_pos).le ha').trans (by linarith [Real.pi_le_four])) hm'.le
  have hc : |polaronR d U * (turn (d := d) A m x - turn (d := d) A m y)| ≤ 4 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul hm hb (abs_nonneg _) hm'.le).trans_eq (mul_div_cancel₀ _ hm'.ne')
  simpa only [sq_abs,mul_pow,show (4:ℝ)^2 = 16 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) hc 2

def pad (hu : 0 < U) : Strip d L U where
  S := around (d := d) A (2*⌈polaronR d U⌉₊)
  B := around (d := d) A (2*⌈polaronR d U⌉₊+2)
  θ := turn (d := d) A ⌈polaronR d U⌉₊
  zero := fun _ h => by rw [turn,ramp_zero A h]; simp
  gradient := fun _ _ h => turn_grad A (polaronR_pos d hu) (Nat.le_ceil _) h
  sub := around_mono A (by omega)
  near := fun _ hx _ ha => around_mono A (Nat.le_succ _) (around_step A hx ha)
  support := by
    intro S hs hc hd y hy
    obtain ⟨z,hz,h⟩ := Finset.not_disjoint_iff.mp hd
    exact around_two A h (connected_small _ hs hc hz hy)

lemma pad_value (hu : 0 < U) (hx : x ∈ around (d := d) A ⌈polaronR d U⌉₊) :
    (pad A hu).θ x = Real.pi / 2 := by
  have hp := (polaronR_pos d hu).trans_le (Nat.le_ceil (polaronR d U))
  change turn (d := d) A ⌈polaronR d U⌉₊ x = _
  rw [turn,ramp_one A hx,mul_div_cancel_right₀ _ hp.ne']

end ExactHubbard.Join
