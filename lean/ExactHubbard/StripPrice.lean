-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.AreaPrice
public import ExactHubbard.PointCost
public import ExactHubbard.LowAlgebra
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L q : ℕ} [NeZero L] {U B C₀ : ℝ}
    {P : Law (Draw d q)} {O : Region d L}

def shiftedZone (U : ℝ) (O : Region d L) (t : Draw d q) :=
  zone (d := d) (shift O t) (radius d U)

lemma avg_count (hr : 1 ≤ polaronR d U) (hB : 1 ≤ B) (hs : 10 ≤ width d U q)
    (hq : 0 < q) (hd : q ∣ L) (hP : ProductLaw (d := d) P B)
    (ho : UnionGrid (d := d) q O) (f : Ensemble d L) :
    P.mean (fun t => ∑ x ∈ shiftedZone (d := d) U O t, count f x) ≤
      K d B / width d U q * f.defects q O := by
  have h := mean_zone hq hd hP ho (rad_side hr hs) (count f) (count_nonneg f)
  rw [surface_count hd O] at h
  exact h.trans (mul_le_mul_of_nonneg_right (scaled_prob hr hB hq) (Leaf.defects_nonneg _ _ _))

lemma avg_volume (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hB : 1 ≤ B) (hs : 10 ≤ width d U q)
    (hq : 0 < q) (hd : q ∣ L) (hP : ProductLaw (d := d) P B)
    (ho : UnionGrid (d := d) q O) :
    P.mean (fun t => regionVol (d := d) U (shiftedZone (d := d) U O t)) ≤
      K d B * area (d := d) U q O := by
  exact (avg_area hu hq hd hP ho (rad_side hr hs)).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith only [hs] : 0 < width d U q)).mp
      (scaled_prob hr hB hq)) (area_nn hu _ _))

lemma avg_border (hu : 0 < U) (hB : 1 ≤ B) (hq : 0 < q) (hd : q ∣ L)
    (hP : ProductLaw (d := d) P B) (ho : UnionGrid (d := d) q O) :
    P.mean (fun t => regionVol (d := d) U (border (d := d) (shift O t))) ≤
      K d B * (1 / polaronR d U) * area (d := d) U q O := by
  have h := avg_area hu hq hd hP ho (Nat.zero_le q)
  simp_rw [zone_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (area_nn hu _ _))
  have hr := polaronR_pos d hu
  have hb : 0 < B := by linarith
  rw [prob,width,K]
  push_cast
  field_simp
  nlinarith [show 0 ≤ (d.toNat:ℝ)*B by positivity]

def overall (d : Dim) (B C₀ : ℝ) := (2 * Strip.removeCost d B C₀ + 4 + 3 * cutConst d C₀) * K d B + 1

lemma coeff {C D K ρ ε t : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (hr : 0 ≤ ρ) (he : 0 ≤ ε) (ht : 0 ≤ t) :
    (C * (ρ + 2*t) + 4*ε) * K + 3*D*K*t ≤ ( (2*C+4+3*D)*K + 1) * (ε+t+ρ) := by
  linarith only [mul_nonneg (mul_nonneg hc hk) hr,mul_nonneg (mul_nonneg hc hk) he,
    mul_nonneg (mul_nonneg hd hk) he,mul_nonneg (mul_nonneg hd hk) hr,
    mul_nonneg hk ht,mul_nonneg hk hr,he,ht,hr]

end ExactHubbard.Join
