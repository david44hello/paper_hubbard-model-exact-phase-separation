-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Cutoff
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface HubbardCoexistence.Phys
open scoped Classical

namespace ProbeScale
variable {s : ℝ}

def count (s : ℝ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => count s i * ⌈((count s i:ℝ) * s)^9⌉₊

def side (s : ℝ) (i : ℕ) := (count s i:ℝ) * s

lemma nested (s : ℝ) (i : ℕ) : count s i ∣ count s (i+1) := by
  rw [count]; exact dvd_mul_right _ _

lemma positive (hs : 2 ≤ s) (i : ℕ) : 0 < count s i := by
  have h : 0 < s := by linarith
  induction i with
  | zero => simp [count]
  | succ i ih =>
    rw [count]
    exact Nat.mul_pos ih (Nat.ceil_pos.mpr (by positivity))

lemma step (hs : 2 ≤ s) (i : ℕ) :
    side s i ^ 10 ≤ side s (i+1) ∧ side s (i+1) ≤ side s i ^ 100 := by
  have h : 2 ≤ side s i := hs.trans (le_mul_of_one_le_left
    (by linarith) (by exact_mod_cast positive hs i))
  have hp : 1 ≤ side s i := by linarith
  have he : side s (i+1) = (⌈side s i ^ 9⌉₊:ℝ) * side s i := by
    simp only [side,count,Nat.cast_mul]
    ring
  rw [he,show side s i ^ 10 = side s i ^ 9 * side s i from pow_succ _ 9]
  constructor
  · exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)
  have hu := Nat.ceil_lt_add_one (pow_nonneg (show 0 ≤ side s i by linarith) 9)
  have hv : (⌈side s i ^ 9⌉₊:ℝ) ≤ side s i ^ 10 := by
    rw [pow_succ _ 9]
    linarith only [hu,one_le_pow₀ hp (n := 9),
      mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 ≤ side s i by linarith) 9)]
  apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ side s i by linarith)).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ hp (by norm_num)

lemma lower_bound (hs : 2 ≤ s) (i : ℕ) : s ^ (10^i : ℕ) ≤ side s i := by
  have hp : 0 ≤ s := by linarith
  induction i with
  | zero => simp [side,count]
  | succ i ih =>
    rw [pow_succ 10 i,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih _).trans (step hs i).1

lemma large_first {M : ℕ} (h : (M:ℝ)+2 ≤ s) : M+2 ≤ count s 1 := by
  change M+2 ≤ count s (0+1)
  rw [count,count,one_mul,Nat.cast_one,one_mul]
  have hs : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hx := h.trans ((le_self_pow₀ hs (by decide : (9:ℕ) ≠ 0)).trans (Nat.le_ceil _))
  exact_mod_cast hx

lemma large_size {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ L : ℕ, N ≤ L ∧ IsEvenTorusSize L ∧ q ∣ L := by
  refine ⟨q * (2*(N+2)),?_,?_,dvd_mul_right _ _⟩
  · exact le_trans (by omega : N ≤ 2*(N+2)) (Nat.le_mul_of_pos_left _ hq)
  · exact ⟨le_trans (by omega : 4 ≤ 2*(N+2)) (Nat.le_mul_of_pos_left _ hq),
      (even_two.mul_right _).mul_left _⟩

lemma layouts {d : Dim} {U S ρ : ℝ} {q M : ℕ}
    (hq : 0 < q) (hc : CorrectPeriod (polaronR d U) ρ q)
    (he : (q:ℝ) / polaronR d U = s) (hi : s ∈ Set.Icc S (S+1))
    (hS : (M:ℝ)+2 ≤ S) (k N : ℕ) :
    ∃ L : ℕ, ∃ _ : NeZero L, N ≤ L ∧ IsEvenTorusSize L ∧
      ∃ G : Layout d L, G.Canonical ∧ G.Suitable U S ρ M k ∧ G.scale U 0 = s ∧
        G.scale U k = side s k := by
  have hs : 2 ≤ s := by linarith [hi.1,Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨L,hn,hl,hf⟩ := large_size (Nat.mul_pos (positive hs k) hq) (max N (2*q))
  have : NeZero L := ⟨by have := hl.1; omega⟩
  let grid := symGrid d L q ((dvd_mul_left _ _).trans hf) ((le_max_right _ _).trans hn)
  let _ := Fintype.toEncodable (V d L)
  let G : Layout d L :=
    ⟨q,k,M,count s,rfl,nested s,positive hs,hf,grid,Encodable.encode,Encodable.encode_injective⟩
  have hsc (i : ℕ) : G.scale U i = side s i := by
    change ((count s i * q : ℕ):ℝ) / polaronR d U = _
    rw [Nat.cast_mul,mul_div_assoc,he]; rfl
  have hzero : G.scale U 0 = s := by rw [hsc]; simp [side,count]
  refine ⟨L,inferInstance,(le_max_left _ _).trans hn,hl,G,fun _ => rfl,⟨rfl,rfl,hzero.symm ▸ hi,?_,hc,
    fun _ => large_first (hS.trans hi.1)⟩,hzero,hsc _⟩
  intro i _
  rw [hsc,hsc]
  exact step hs i

end ProbeScale
end ExactHubbard
