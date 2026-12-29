-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripAverage
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L q r : ℕ} [NeZero L] {U B : ℝ} {P : Law (Draw d q)} {O : Region d L}

def width (d : Dim) (U : ℝ) (q : ℕ) := (q:ℝ)/polaronR d U
def radius (d : Dim) (U : ℝ) := ⌈polaronR d U⌉₊ + 2
def area (U : ℝ) (q : ℕ) (O : Region d L) :=
  width d U q ^ (d.toNat-1) * (surfaceCubes d q O).card
def K (d : Dim) (B : ℝ) := 15 * (d.toNat:ℝ) * B

lemma rad_bound (hr : 1 ≤ polaronR d U) :
    (radius d U:ℝ)+1 ≤ 5*polaronR d U := by
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ polaronR d U)
  rw [radius]; push_cast; linarith

lemma rad_side (hr : 1 ≤ polaronR d U) (hs : 10 ≤ width d U q) :
    radius d U ≤ q := by
  have h := (le_div_iff₀ (by linarith : 0 < polaronR d U)).mp hs
  exact_mod_cast (show (radius d U:ℝ) ≤ q by linarith only [rad_bound hr,hr,h])

lemma area_nn (hu : 0 < U) (q : ℕ) (O : Region d L) : 0 ≤ area (d := d) U q O := by
  have hr := polaronR_pos d hu
  unfold area width; positivity

lemma K_nn (d : Dim) (hb : 1 ≤ B) : 0 ≤ K d B := by
  have : 0 < B := by linarith
  unfold K; positivity

lemma scaled_prob (hr : 1 ≤ polaronR d U) (hb : 1 ≤ B) (_hq : 0 < q) :
    prob d B q (radius d U) ≤ K d B / width d U q := by
  have hr' : 0 < polaronR d U := by linarith
  have hb' : 0 < B := by linarith
  rw [width,div_div_eq_mul_div,prob,K]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (rad_bound hr)
    (show 0 ≤ 3*(d.toNat:ℝ)*B by positivity)]

theorem avg_area (hu : 0 < U) (hq : 0 < q) (hd : q ∣ L) (hP : ProductLaw (d := d) P B)
    (ho : UnionGrid (d := d) q O) (hr : r ≤ q) :
    P.mean (fun t => regionVol (d := d) U (zone (d := d) (shift O t) r)) ≤
      prob d B q r * width d U q * area (d := d) U q O := by
  have hp := polaronR_pos d hu
  have h := mean_zone hq hd hP ho hr (fun _ => 1 / polaronR d U ^ d.toNat) (fun _ => by positivity)
  simp only [Finset.sum_const,nsmul_eq_mul,surface_size hd] at h
  have heq (x : ℝ) : x * (1 / polaronR d U ^ d.toNat) = x / polaronR d U ^ d.toNat := by ring
  simp only [heq] at h
  refine h.trans_eq ?_
  rw [area,← mul_assoc, mul_assoc (prob d B q r), mul_comm (width d U q),
    ← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide),width,div_pow]
  ring

lemma zone_zero (A : SetOfSites d L) : zone (d := d) A 0 = border (d := d) A := by
  ext x
  rw [mem_zone]
  simp only [Nat.le_zero]
  constructor
  · rintro ⟨z,hz,he⟩
    have hh : x = z := Whitney.torusMaxDist_eq_zero.mp he
    exact hh.symm ▸ hz
  · exact fun h => ⟨x,h,Whitney.torusMaxDist_self x⟩

end ExactHubbard.Join
