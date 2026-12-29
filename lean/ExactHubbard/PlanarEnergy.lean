-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarComponent
public import ExactHubbard.SurfaceRegister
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

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

def totalEx (p l : ℕ) [NeZero p] (W : Window) (R μ τ : ℝ) (f : Family (Fin n) L) :=
  ∑ i, partSingleMean2DC p l (fun x => f x i) fun P ω =>
    (partTruncPair P (partNoReadRegion τ P Finset.univ ω) (fun x => f x i) ω).excess W R μ Finset.univ

def totalD (p l : ℕ) [NeZero p] (W : Window) (R : ℝ) (f : Family (Fin n) L) :=
  ∑ i, D_chiC p l W R (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (fun x => f x i)

def totalLoss (p l : ℕ) [NeZero p] (τ : ℝ) (f : Family (Fin n) L) :=
  ∑ i, partSingleMean2DC p l (fun x => f x i) fun P ω =>
    (partRawPair P (fun x => f x i) ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ

def lossRate (l : ℕ) (R τ : ℝ) := (partLossConst/τ^2)*((l:ℝ)/R)^2

def kinRate (W : Window) (l : ℕ) (R μ δ τ : ℝ) :=
  δ + (8 * (1 + 1/δ) * (R / (W.s:ℝ))^2 + max 0 (R^2*μ)) * lossRate l R τ

def volRate (l q L : ℕ) (τ : ℝ) :=
  step1ExConst2D * (τ + 1 / (l:ℝ) + (l:ℝ)/(q:ℝ)) + 8/(L:ℝ)

lemma family_nsq (f : Family (Fin n) L) :
    (∑ i, nsq (fun x => f x i)) = nsq f := by
  unfold nsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => (PiLp.norm_sq_eq_of_L2 _ (f x)).symm

set_option maxHeartbeats 1800000 in
theorem family_energy (ht : IsEvenTorusSize L) (hL : 4 ≤ L)
    (D : WeakExchange.Grid .d2 L q) (hp : CellParams L p l) (hl : 2*l ≤ q)
    (hbig : 100*l+6 < L) (W : Window) (hτ : 0 < τ) (hR : 0 < R) (hd : 0 < δ)
    {f : Family (Fin n) L} (hf : nsq f = 1) (m μ : ℝ) :
    totalEx p l W R μ τ f + (1+δ)*totalD p l W R f ≤
      surfaceEnergy .d2 R m Finset.univ f + kinRate W l R μ δ τ * (R^2*kinetic .d2 Finset.univ f) +
      |m-R^2*μ| * occupation .d2 Finset.univ f +
      volRate l q L τ * vol .d2 R (Finset.univ : Region .d2 L) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    component_energy ht hL D hp hl hbig W (μ := μ) (m := m/R^2) hτ hR hd (fun x => f x i))
  dsimp only at h
  rw [mul_div_cancel₀ m (by positivity : R^2 ≠ 0)] at h
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Coherent.surface_register,
    Coherent.kinetic_register,Coherent.occupation_register,family_nsq,hf,mul_one] at h
  unfold totalEx totalD kinRate lossRate volRate
  linarith only [h]

theorem family_loss (D : WeakExchange.Grid .d2 L q) (hp : CellParams L p l)
    (hl : 2*l ≤ q) (hbig : 100*l+6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (f : Family (Fin n) L) :
    totalLoss p l τ f ≤ lossRate l R τ * (R^2*kinetic .d2 Finset.univ f) := by
  unfold totalLoss
  rw [← Coherent.kinetic_register,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    partSingleMean2D_univ_traceLoss_le D hp hl hbig hτ hR (fun x => f x i)

end PlanarCost

end ExactHubbard.Coherent
