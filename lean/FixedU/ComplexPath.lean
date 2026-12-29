-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OutsideCells
import all WeakExchange.OutsideCells
public import FixedU.ComplexOccupancy
import Mathlib

@[expose] public section
noncomputable section

open HubbardCoexistence HubbardCoexistence.Phys HubbardSurface WeakExchange
open HubbardCoexistence.Phys.Plaquette WeakExchange.Outside

variable {d : Dim} {L : ℕ} [NeZero L]

namespace FixedU

private lemma weightedOrdCost_parts (ϕ : Sites d L → ℝ) (x y : Sites d L)
    (f : TJConf (Sites d L) → ℂ) :
    weightedOrdCost (stdSign _) ϕ x y f =
      weightedOrdCost (stdSign _) ϕ x y (fun η => (f η).re) +
      weightedOrdCost (stdSign _) ϕ x y (fun η => (f η).im) := by
  unfold weightedOrdCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [norm_parts, mul_add]
  · simp only [norm_parts, mul_add, Complex.real_smul, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, smul_eq_mul]
  · simp

private lemma weightedKinetic_parts (R : ℝ) (ϕ : Sites d L → ℝ)
    (f : TJConf (Sites d L) → ℂ) :
    weightedKinetic d R ϕ f =
      weightedKinetic d R ϕ (fun η => (f η).re) +
      weightedKinetic d R ϕ (fun η => (f η).im) := by
  simp only [weightedKinetic, weightedOrdCost_parts ϕ,
    Finset.sum_add_distrib, mul_add]

private lemma pathCost_parts (f : TJConf (Sites d L) → ℂ)
    (x : Sites d L) (w : List (Sites d L)) :
    HubbardCoexistence.Phys.Plaquette.pathCost (stdSign _) f x w =
      HubbardCoexistence.Phys.Plaquette.pathCost (stdSign _) (fun η => (f η).re) x w +
      HubbardCoexistence.Phys.Plaquette.pathCost (stdSign _) (fun η => (f η).im) x w := by
  induction w generalizing x with
  | nil => simp [HubbardCoexistence.Phys.Plaquette.pathCost]
  | cons y w ih =>
    have hs := weightedOrdCost_parts (fun _ => 1) x y f
    simp only [weightedOrdCost_one] at hs
    simp only [HubbardCoexistence.Phys.Plaquette.pathCost, hs, ih]
    exact add_add_add_comm _ _ _ _

end FixedU

namespace WeakExchange.Reading

lemma sum_phi_sq_pathCost_le_C (A : Region d L) {r R L_ϕ : ℝ}
    (hR : 0 < R) (hLϕ : 0 ≤ L_ϕ)
    (ϕ : Sites d L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ)
    (k : ℕ) {z : Sites d L} {w : List (Sites d L)}
    (hw : IsWalk (torusGraph d.toNat L).Adj z w)
    (hz_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + z)| ≤ (k : ℝ) * L_ϕ)
    (hdist : (torusMaxDist z 0 : ℝ) + (w.length : ℝ) ≤ r)
    (f : TJConf (Sites d L) → ℂ) :
    ∑ x : Sites d L, ϕ x ^ 2 * HubbardCoexistence.Phys.Plaquette.pathCost (stdSign _) f (x + z) (w.map (x + ·)) ≤
      (w.length : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
        4 * (((k + w.length : ℕ) : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
  have hre := Outside.sum_phi_sq_pathCost_le A hR hLϕ ϕ hsupp hlip k hw hz_lip hdist
    (fun η => (f η).re)
  have him := Outside.sum_phi_sq_pathCost_le A hR hLϕ ϕ hsupp hlip k hw hz_lip hdist
    (fun η => (f η).im)
  conv_lhs =>
    simp only [FixedU.pathCost_parts f, mul_add, Finset.sum_add_distrib]
  rw [FixedU.weightedKinetic_parts R ϕ f, FixedU.occupation_parts (thicken d r A) f]
  refine (add_le_add hre him).trans_eq ?_
  rw [← mul_add, add_add_add_comm, ← mul_add, ← mul_add]

end WeakExchange.Reading
