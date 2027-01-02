-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LinkCost
public import ExactHubbard.UniformShare
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

def cutConst (d : Dim) (C₀ : ℝ) := shortFactor d C₀ + 1 + 20 * (d.toNat:ℝ)

def cutFee (d : Dim) {L : ℕ} [NeZero L] (U C₀ : ℝ) (A : SetOfSites d L) :=
  cutConst d C₀ * regionVol (d := d) U (border (d := d) A)

lemma share_bound (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (he : ε ≤ 1) (hl : 3 ≤ L) (f : Ensemble d L) (A : SetOfSites d L)
    (a₀ μ : ℝ) (κ : V d L → ℝ) {s : ℝ} (hs : |s| = 1)
    (h : ∀ x ∈ A, ∀ y ∉ A, (torusGraph d.toNat L).Adj x y →
      s * link f U x y ≤ 10 / polaronR d U ^ d.toNat) :
    s * ((∑ x ∈ A, shareAt f Z U a₀ μ κ x) - f.energy Z U a₀ μ A κ) ≤ cutFee d U C₀ A := by
  have hr := polaronR_pos d hu
  have hb := bond_remainder (d := d) hl A (fun x y => s * link f U x y)
    (show 0 ≤ 10 / polaronR d U ^ d.toNat by positivity)
    (fun x y hxy => by rw [link_off _ _ _ _ hxy,mul_zero]) h
  simp only [← Finset.mul_sum] at hb
  have hz := (share_error A _ (on_empty_set hA f)).trans (cross_cost hA hu hc he f A)
  have hi (a b t : ℝ) (h : |a-b| ≤ t) : s*(b-a) ≤ t := by
    apply (le_abs_self _).trans
    rwa [abs_mul,hs,one_mul,abs_sub_comm]
  have ht := hi _ _ _ hz
  have hd : 2*(d.toNat:ℝ)*(10 / polaronR d U ^ d.toNat)*(border (d := d) A).card =
      20*d.toNat*regionVol (d := d) U (border (d := d) A) := by unfold regionVol; ring
  rw [hd] at hb
  rw [regional,cutFee,cutConst]
  simp only [shareAt,Finset.sum_add_distrib]
  linarith only [hb,ht]

lemma part_clean (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (he : ε ≤ 1) (hl : 3 ≤ L) (f : Ensemble d L) (A : SetOfSites d L)
    (a₀ μ : ℝ) (κ : V d L → ℝ) (h : Clean f A) :
    ∑ x ∈ A, shareAt f Z U a₀ μ κ x ≤ f.energy Z U a₀ μ A κ + cutFee d U C₀ A := by
  have ht := share_bound hA hu hc he hl f A a₀ μ κ (s := 1) (by norm_num)
    (fun _ hx _ hy ha => by rw [one_mul]; exact link_high hu h hx hy ha)
  linarith only [ht]

lemma part_mean (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (he : ε ≤ 1) (hl : 3 ≤ L) {f F : Ensemble d L} (A : SetOfSites d L)
    (a₀ μ : ℝ) (hmean : MeanOf f F) (hd : ∀ x, F.avg (doubleOp x) ≤ 2*exchangeJ U) :
    F.energy Z U a₀ μ A 0 ≤
      A.card * (f.energy Z U a₀ μ Finset.univ 0 / torusSites d L) + cutFee d U C₀ A := by
  have ht := share_bound hA hu hc he hl F A a₀ μ 0 (s := -1) (by norm_num)
    (fun _ _ _ _ ha => by rw [neg_one_mul]; exact link_low hu F hd ha)
  simp_rw [hmean.uniform hA a₀ μ,Finset.sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

end ExactHubbard.Join
