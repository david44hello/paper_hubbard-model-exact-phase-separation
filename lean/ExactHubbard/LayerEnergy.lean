-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NetEnergy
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
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {f f' Ξ : Ensemble d L} {I J : SetOfSites d L}

def layerEnergy (Ξ : Ensemble d L) (U a₀ μ : ℝ) (A : SetOfSites d L) :=
  incident Ξ U A + a₀ * regionVol (d := d) U A - μ * Ξ.avg (localVacancies A)

lemma atom_layer (U a₀ μ : ℝ) (A : SetOfSites d L)
    (h : ∀ x ∈ A, Ξ.avg (doubleOp x) = 0) (κ : V d L → ℝ) :
    ∑ x ∈ A, atom Ξ U a₀ μ κ x =
      a₀ * regionVol (d := d) U A - μ * Ξ.avg (localVacancies A) := by
  have h₁ : Ξ.avg (localDoublons A) = 0 := by
    rw [localDoublons,avg_sum]; exact Finset.sum_eq_zero h
  have h₂ : (∑ x ∈ A, κ x * Ξ.avg (doubleOp x)) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [h x hx,mul_zero]
  rw [atom_sum,h₁,h₂,chargeOp,avg_sub,h₁]
  ring

/-- The joined trial lower bound with completely unprojected
interior terms. Long interactions are charged only on the layer. -/
theorem trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (hg : Gap (d := d) I J) (hf : Same I Ξ f) (hf' : Same J Ξ f')
    (hc : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) :
    let A := (I ∪ J)ᶜ;
    -p * volume d U L - cost (d := d) U ε κ I ≤
      f.energy Z U a₀ μ I κ + f'.energy Z U a₀ μ J 0 +
      layerEnergy Ξ U a₀ μ A +
      shortFactor d C₀ / polaronR d U^d.toNat * (∑ x ∈ expandTwo (d := d) A, count Ξ x) +
      ε * regionVol (d := d) U A := by
  intro A
  let κ' (x : V d L) := if x ∈ I then κ x else 0
  have hk' (x) : κ' x ∈ Set.Icc (0:ℝ) (U/4) := by
    unfold κ'; split
    · exact hk x
    exact ⟨le_rfl,by linarith only [h.large]⟩
  have h₁ := Remove.few_mixed d h.positive (by linarith only [h.large]) h.cost h.small
    h.interaction h.slope.1 hl κ' hk' Ξ
  have he : cost (d := d) U ε κ' Finset.univ = cost (d := d) U ε κ I := by
    unfold cost κ'
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have h₂ := (abs_le.mp (meeting_bound h.pos h.positive.le h.interaction
    (Finset.Subset.refl (expandTwo (d := d) A)) Ξ)).2
  have h₃ := atom_layer U a₀ μ A (fun x hx => hc x (Finset.mem_compl.mp hx)) κ'
  rw [he,hg.three_regions h.interaction,hf.energy Z U a₀ μ (κ' := κ) (fun _ hx => ite_eq_left hx),
    hf'.energy Z U a₀ μ (κ := κ') (κ' := 0)
      (fun _ hx => ite_eq_right (Finset.disjoint_right.mp hg.disjoint hx)),regionEnergy] at h₁
  unfold layerEnergy
  dsimp only [A] at *
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Coherent
