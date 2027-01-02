-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedTriple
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {α β γ δ η ξ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ] [Fintype ι] [Fintype κ]
    (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)

def surfaceDiff (d : Dim) {L : ℕ} [NeZero L] (A B : SetOfSites d L)
    (R μ : ℝ) (F : TJConf (V d L) → ℂ) :=
  surfaceEnergy d R μ Finset.univ F - surfaceEnergy d R μ A F - surfaceEnergy d R μ B F

def measuredSurface (R μ : ℝ) (g : TJConf (V d L) → ℝ) :=
  ∑ i, ∑ j, ∑ t : Finset η × ξ, ∑ Q ∈ B.powerset, ∑ E ∈ A.powerset,
    surfaceDiff d A B R μ (LocalGauge.gauged g (erasedWave W w D (u i) (v j) E Q t))

theorem projected_surface {U : ℝ} (hL : 4 ≤ L) (hu : 0 < U) (h : Gap (d := d) A B)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g) (μ : ℝ) :
    projectedSum A B W w D u v (layerTest (d := d) U (exchangeDensity d.toNat) μ (A ∪ B)ᶜ) ≤
      measuredSurface W w D u v (polaronR d U) μ g := by
  unfold projectedSum measuredSurface
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun t _ => charge_free_surface W w D (u i) (v j) hL hu h hg μ t

end ExactHubbard.Coherent
