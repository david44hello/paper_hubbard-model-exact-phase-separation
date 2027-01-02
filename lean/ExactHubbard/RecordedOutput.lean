-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SupportAssembly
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

def payVector (A B : SetOfSites d L) (T : Op d L) (ψ : Vec d L) :=
  ∑ D ∈ B.powerset, ∑ E ∈ A.powerset,
    expect T (erase (d := d) A E (erase (d := d) B D ψ))

lemma erase_zero (A D : SetOfSites d L) : erase (d := d) A D 0 = 0 := by
  simpa using erase_smul A D (0:ℂ) (0 : Vec d L)

lemma pay_zero (A B : SetOfSites d L) (T : Op d L) :
    payVector (d := d) A B T 0 = 0 := by simp [payVector,erase_zero,expect]

def chargeFree (A B : SetOfSites d L) (T : Op d L) (H : Tri d L) :=
  ∑ D ∈ B.powerset, ∑ E ∈ A.powerset,
    expect T (triple A B (firstBranch A E (secondBranch B D H)))

theorem project_output (h : Disjoint A B) (hu : Carried A u) (hv : Carried B v)
    (hc : NoInterior (A ∪ B) D) (q : ι → ℤ) (T : Op d L) :
    ∑ p, payVector A B T (output W w D u v q p) =
      ∑ i, ∑ j, ∑ t, chargeFree A B T (raw B W w D (u i) (v j) t) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single ∅]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single ∅]
    · rw [output,triple_amplitude]
      refine Finset.sum_congr rfl fun D' hd => Finset.sum_congr rfl fun E he => ?_
      exact projected_triple h (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp he)
        (q i) (raw B W w D (u i) (v j) t) T
    · intro Z _ hz
      rw [output_zero_last W w D u v hv hc q i j t ∅ Z hz,pay_zero]
    simp
  · intro Z _ hz
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [output_zero_first W w D u v h hu hv q i j t.1 Z t.2 hz,pay_zero]
  simp

def projectedSum (A B : SetOfSites d L) (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β) (T : Op d L) :=
  ∑ i, ∑ j, ∑ t, chargeFree A B T (raw B W w D (u i) (v j) t)

theorem project_assembled (h : Disjoint A B) (hu : Carried A u) (hv : Carried B v)
    (hc : NoInterior (A ∪ B) D) (U μ : ℝ) :
    projectedCost A B U μ (assemble A B (ordered (d := d) A) (ordered (d := d) (A ∪ B))
      W w (D.layerMap η) u v) =
      projectedSum A B W w D (split (d := d) A u) v
        (layerTest (d := d) U (exchangeDensity d.toNat) μ (A ∪ B)ᶜ) :=
  project_output W w D (split (d := d) A u) v h (split_carried hu) hv hc (fun i => i.2.val) _

end ExactHubbard.Coherent
