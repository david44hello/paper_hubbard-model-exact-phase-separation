-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftedLayer
public import ExactHubbard.MeasuredInterior
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L]

def grandTest (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L) (κ : V d L → ℝ) : Op d L :=
  ((polaronR d U ^ 2:ℝ):ℂ) •
    (regionOp Z U A - ∑ x ∈ A, (κ x:ℂ) • doubleOp x) +
    ((a₀ * regionVol (d := d) U A:ℝ):ℂ) • (1 : Op d L) - (μ:ℂ) • chargeOp A

lemma grand_local (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L) (κ : V d L → ℝ) :
    LocalOn A (grandTest Z U a₀ μ A κ) := by
  have hl : LocalOn A (localDoublons A) := .finset_sum _ _ fun _ hx => local_double hx
  have he : LocalOn A (localVacancies A) := .finset_sum _ _ fun _ hx => local_empty hx
  have h : LocalOn A (regionOp Z U A) := by
    rw [regionOp]
    refine .add (.add (.smul _ (.finset_sum _ _ (fun x hx =>
      .finset_sum _ _ (fun y hy => ?_)))) (.smul _ hl))
      (.finset_sum _ _ (fun S hs => extend_local (local_term Z S) (Finset.mem_powerset.mp hs)))
    split
    · exact extend_local (local_bond x y U) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    exact .zero
  exact .sub (.add (.smul _ (.sub h (.finset_sum _ _ fun _ hx => .smul _ (local_double hx))))
    (.smul _ .one)) (.smul _ (.sub he hl))

lemma avg_identity (f : Ensemble d L) : f.avg 1 = 1 := by
  simp only [Ensemble.avg,expect_one (d := d),f.unit]

lemma grand_avg (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L)
    (κ : V d L → ℝ) (f : Ensemble d L) :
    f.avg (grandTest Z U a₀ μ A κ) = f.energy Z U a₀ μ A κ := by
  simp only [grandTest,avg_sub,avg_real,avg_add,avg_identity,avg_sum,mul_one,energy_formula]

def layerTest (U a μ : ℝ) (A : SetOfSites d L) : Op d L :=
  (∑ x, ∑ y, if x ∈ A ∨ y ∈ A then
    if (torusGraph d.toNat L).Adj x y then ((polaronR d U^2 / 2:ℝ):ℂ) • bondEnergy U x y else 0
    else 0) + ((a * regionVol (d := d) U A:ℝ):ℂ) • (1 : Op d L) - (μ:ℂ) • localVacancies A

lemma layer_avg (U a μ : ℝ) (A : SetOfSites d L) (f : Ensemble d L) :
    f.avg (layerTest (d := d) U a μ A) = layerEnergy f U a μ A := by
  simp only [layerTest,avg_sub,avg_real,avg_add,avg_identity,avg_sum,mul_one,layerEnergy,Restore.incident]
  congr 2
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    unfold link
    split_ifs <;> simp only [avg_real,avg_zero]

lemma avg_smul (T : Op d L) (ψ : Vec d L) (r : ℝ) :
    expect T ((r:ℂ) • ψ) = r^2 * expect T ψ := by
  rw [expect,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,sq]
  rfl

end ExactHubbard.Coherent
