-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegionalTerms
public import FixedU.ChargeScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U : ℝ}

/-- The operation acts on S. All base interactions touching S and
all endpoint charges in the cost estimate are contained in B. -/
structure Strip (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) where
  S : SetOfSites d L
  B : SetOfSites d L
  θ : V d L → ℝ
  zero : ∀ x ∉ S, θ x = 0
  gradient : ∀ x y, (torusGraph d.toNat L).Adj x y →
    polaronR d U ^ 2 * (θ x - θ y)^2 ≤ 16
  sub : S ⊆ B
  near : ∀ x ∈ S, ∀ y, (torusGraph d.toNat L).Adj x y → y ∈ B
  support : ∀ T : SetOfSites d L, T.card ≤ 3 →
    ((torusGraph d.toNat L).induce (T : Set (V d L))).Connected →
    ¬ Disjoint T S → T ⊆ B

lemma exchange_scale (d : Dim) (hu : 0 < U) (hr : 1 ≤ polaronR d U) :
    polaronR d U ^ 2 * exchangeJ U ≤ 1 := by
  have he : polaronR d U ^ 2 * exchangeJ U * polaronR d U ^ d.toNat = 1 := by
    rw [mul_right_comm,radius_identity d hu,exchangeJ]
    field_simp
  exact (le_mul_of_one_le_right (by unfold exchangeJ; positivity)
    (one_le_pow₀ hr)).trans_eq he

namespace Strip

variable (T : Strip d L U) (f : Ensemble d L)

def applyTo := run T.θ f T.S.toList
def fee (x : V d L) := if x ∈ T.B then count f x else 0
def saved (x : V d L) := polaronR d U ^ 2 * Real.sin (T.θ x)^2 * f.avg (doubleOp x)

lemma fee_nn (x : V d L) : 0 ≤ T.fee f x := by
  unfold fee; split <;> [exact count_nonneg _ _; exact le_rfl]

lemma saved_nn (x : V d L) : 0 ≤ T.saved f x :=
  mul_nonneg (by positivity) (avg_double _ _)

lemma factor_eq (x : V d L) : factor T.θ T.S.toList x = Real.cos (T.θ x) := by
  simp only [factor,Finset.mem_toList]
  split
  · rfl
  · rename_i hx; rw [T.zero x hx,Real.cos_zero]

lemma double_eq (x : V d L) : (T.applyTo f).avg (doubleOp x) =
    Real.cos (T.θ x)^2 * f.avg (doubleOp x) := by
  rw [applyTo,run_double _ _ _ _ T.S.nodup_toList,T.factor_eq]

lemma empty_eq (x : V d L) : (T.applyTo f).avg (emptyOp x) =
    Real.cos (T.θ x)^2 * f.avg (emptyOp x) := by
  rw [applyTo,run_empty _ _ _ _ T.S.nodup_toList,T.factor_eq]

lemma hop_eq {x y : V d L} (hne : x ≠ y) :
    (T.applyTo f).avg (bondHopD x y) =
      Real.cos (T.θ x) * Real.cos (T.θ y) * f.avg (bondHopD x y) := by
  rw [applyTo,run_hop _ _ hne _ T.S.nodup_toList,T.factor_eq,T.factor_eq]

lemma touch_le (x : V d L) : touched f T.S.toList x ≤ T.fee f x := by
  simp only [touched,Finset.mem_toList]
  split
  · rename_i h; rw [fee,ite_eq_left (T.sub h)]
  · exact T.fee_nn f x

lemma spin_le {x y : V d L} (hne : x ≠ y) :
    |(T.applyTo f).avg (singletOp x y) - f.avg (singletOp x y)| ≤ 26 * (T.fee f x + T.fee f y) :=
  (run_spin T.θ f hne _ T.S.nodup_toList).trans
    (mul_le_mul_of_nonneg_left (add_le_add (T.touch_le f x) (T.touch_le f y)) (by norm_num))

end Strip

end ExactHubbard.Join
