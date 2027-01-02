-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ScaleErrors
public import ExactHubbard.FaceSums
public import ExactHubbard.SmoothControl
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t ξ : ℝ} {P : Setup d ν} {W : Plan P U} {L : ℕ} [NeZero L]

namespace Scale
variable (T : Scale W t)

def center (T : Scale W t) := rhoStarConst d * T.ℓ^d.toNat / 2

def discrepancy (T : Scale W t) (ψ : Vec d L) (z : V d L) :=
  countMean ψ (centered (d := d) T.Q z T.center)
    (smooth (d := d) (Faces.profile (d := d) W.q T.Q z) T.center)

lemma commutator (hν : 0 < ν) (hξ : 0 < ξ) (ht : Ready P ξ t)
    (hL : 4*T.Q ≤ L) (hd : T.Q ∣ L) (hc : RotationControl (d := d) (W.Y L) U P.C)
    (z : V d L) (y : Vec d L) :
    let χ := Faces.profile (d := d) W.q T.Q z
    ‖(W.Y L).symm (diagOp (smooth (d := d) χ T.center) y) -
      diagOp (smooth (d := d) χ T.center) ((W.Y L).symm y)‖ ≤ ξ * width d ν T.ℓ * ‖y‖ := by
  have hh := hc.smooth_bound (Δ := 16 / W.q) (by positivity)
    (Faces.bounds (d := d) T.qdiv hd z) (Faces.regular (d := d) T.qdiv hd z) T.center y
  have hu := W.pos
  have hC := P.hC
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Faces.changes (d := d) W.hq (T.base_small ht) hL z)
      (by positivity)).trans (T.rotation_error hν hξ ht)) (norm_nonneg _))

lemma to_sharp (hν : 0 < ν) (hν' : ν < 1/2) (hξ : ξ ∈ Set.Ioc (0:ℝ) 1)
    (ht : Ready P ξ t) (hL : 4*T.Q ≤ L) (hd : T.Q ∣ L)
    (hc : RotationControl (d := d) (W.Y L) U P.C)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1)
    (he : ∑ z, T.Events (W.Y L ψ) z ≤ torusSites d L * ξ)
    (hb : ∑ z, T.discrepancy ψ z ≤ torusSites d L * ξ * width d ν T.ℓ) :
    ∑ z, middle (d := d) (pureOp ψ) ν ν T.ℓ T.Q z ≤ 5 * ξ * torusSites d L := by
  let B := rhoStarConst d * T.ℓ^d.toNat
  let r := (1/2-ν)*B
  let s := width d ν T.ℓ
  have hs : 0 < s := T.width_pos hν
  have hr : 0 ≤ r := mul_nonneg (by linarith only [hν'])
    (mul_pos (Sec1.rhoStarConst_pos d) (pow_pos T.ell_pos _)).le
  have hwin : r+s+s = window d ν T.ℓ := by unfold r s width B window; ring
  have hpoint (z : V d L) : middle (d := d) (pureOp ψ) ν ν T.ℓ T.Q z ≤
      2*T.Events (W.Y L ψ) z + 2*ξ^2 + T.discrepancy ψ z / s := by
    have h := smooth_transfer (d := d) ψ (W.Y L) (Faces.profile (d := d) W.q T.Q z)
      ν T.ℓ T.Q z T.center r s (ξ*s) hr hs (mul_pos hξ.1 hs).le
      (by unfold center r B; linarith) (by unfold center r B; linarith) hn
      (T.commutator hν hξ.1 ht hL hd hc z)
    rw [hwin,mul_div_cancel_right₀ _ hs.ne'] at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => hpoint z
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,sites_card,nsmul_eq_mul] at hsum
  have hx := mul_le_mul_of_nonneg_left (show ξ^2 ≤ ξ by nlinarith only [hξ.1,hξ.2])
    (Nat.cast_nonneg (α := ℝ) (torusSites d L))
  linarith only [hsum,he,(div_le_iff₀ hs).mpr hb,hx]

end Scale

end ExactHubbard.Space
