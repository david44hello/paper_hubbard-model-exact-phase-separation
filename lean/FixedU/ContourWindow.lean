-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SharpCount
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {L q k r M : ℕ} [NeZero L] {J b ε c m a η u w : ℝ} {Z : Perturbation d}

def amount (d : Dim) (J b ε c : ℝ) (q k r : ℕ) := cost d J b ε q k r / c

/-- The vacancy window bound for the perturbed Fock Hamiltonian. Constants
are in the original lattice energy units, even for unnormalized vectors. -/
theorem projected (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) (hc : 0 < c)
    (hl : ε * (rhoStarConst d * width d J (blockSide q (k+r)) ^ d.toNat) ≤ u-w)
    (hu : u+w ≤ (1-8*b) * (rhoStarConst d * width d J (blockSide q (k+r)) ^ d.toNat))
    (hch : ChainAt Z J m c a (readingOf D J b M k))
    (hf : FloorAt Z J m 0 c η (readingOf D J b M k)) :
    let A := amount d J b ε c q k r
    ProjectedWindow Z L (blockSide q (k+r)) J m A (A * (a+η) * torusSites d L) u w := by
  intro A h hh ψ hp
  have ht := contour_pure hch hf h hh ψ hp
  rw [zero_mul,zero_add,zero_add] at ht
  apply (window_origin_le ψ hl hu).trans
  apply (origin_pay D hj hJ hb hb' hm hε M ψ).trans
  have he := mul_le_mul_of_nonneg_left ht
    (div_nonneg (cost_pos d hJ hb hε D.positive k r).le hc.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
  apply he.trans_eq
  unfold A amount
  ring

theorem projected_at_top (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hm : enoughInside d b q k r) (hε : 0 < ε) (hc : 0 < c) (hη : 0 < η)
    (hl : ε * (rhoStarConst d * width d J (blockSide q (k+r)) ^ d.toNat) ≤ u-w)
    (hu : u+w ≤ (1-8*b) * (rhoStarConst d * width d J (blockSide q (k+r)) ^ d.toNat))
    {a : ℕ → ℝ} (hch : PlanCharge Z J b m c q M a) (hf : PlanFloor Z J b m 0 c q M) :
    let A := amount d J b ε c q k r
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → blockSide q (k+r) ∣ L →
      ProjectedWindow Z L (blockSide q (k+r)) J m A (A * (a k+η) * torusSites d L) u w := by
  intro A
  filter_upwards [hch k,hf k η hη,eventually_ge_atTop (2*q)] with L h1 h2 hL
  intro inst ht hj
  have hk := (blockSide_dvd_of_le q (Nat.le_add_right k r)).trans hj
  have hd := (dvd_blockSide q k).trans hk
  exact projected _ hj hJ hb hb' hm hε hc hl hu (h1 ht hd hL hk) (h2 ht hd hL hk)

end Count

end FixedU
