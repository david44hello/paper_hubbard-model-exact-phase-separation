-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SwapTrace
public import ExactHubbard.BlockOrder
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

variable {d : Dim} {L : ℕ} [NeZero L]
    {α β γ δ ι κ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype ι] [Fintype κ]
    {W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ}
    {q : ι → ℤ} {A B S : SetOfSites d L}
    {u : ι → Occupation d L → Fock α} {v : κ → Occupation d L → Fock β}
    {g : Occupation d L → ℝ} {T : Op d L}

/-- A joint amplitude retains both electronic configurations coherently.
The output coordinates of the isometry are still a Fock register. -/
def pair (A B : SetOfSites d L) (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q : ι → ℤ) (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)
    (i : ι) (j : κ) (X Y : Occupation d L) :=
  block W w (q i) (signed (d := d) A X)
    (holesAt (d := d) B Y) (pairsAt (d := d) B Y) (u i X) (v j Y)

def vector (A B : SetOfSites d L) (g : Occupation d L → ℝ)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ) (q : ι → ℤ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)
    (p : ι × κ × Finset δ × Occupation d L) :=
  wave (d := d) (Swap.sites A) g (pair A B W w q u v p.1 p.2.1) p.2.2.1 p.2.2.2

def Fixed (A : SetOfSites d L) (q : ι → ℤ) (u : ι → Occupation d L → Fock α) :=
  ∀ i X, ExteriorCount (q i) (signed (d := d) A X) (u i X)

def Order (A : SetOfSites d L) (g : Occupation d L → ℝ) :=
  Swap.Gauge (Swap.separate (Swap.sites (d := d) A)) g

omit [Fintype ι] [Fintype κ] in
lemma pair_inner (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u)
    (B : SetOfSites d L) (v : κ → Occupation d L → Fock β)
    (i : ι) (j : κ) (X X' Y : Occupation d L) :
    ⟪pair A B W w q u v i j X Y,pair A B W w q u v i j X' Y⟫_ℂ =
      ⟪u i X,u i X'⟫_ℂ * (‖v j Y‖:ℂ)^2 := by
  exact block_left hW hw (hu i X) (hu i X') _ _ _

lemma vector_left (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u) (hg : Order A g)
    (B : SetOfSites d L) (v : κ → Occupation d L → Fock β)
    (ht : LocalOn A T) :
    (∑ p, ⟪vector A B g W w q u v p,T (vector A B g W w q u v p)⟫_ℂ) =
      eval (d := d) T (gram u) * (mass v:ℂ) := by
  have he : Swap.Natural (Swap.sites (d := d) A) g T :=
    natural_local (Swap.inside _) hg (fun x hx i => (Swap.sites_mem A x i).mpr hx) ht
  simp only [Fintype.sum_prod_type,vector,wave_left hg he,pair_inner hW hw hu]
  simp_rw [eval_sum]
  rw [eval,eval,Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [gram,mass,Complex.ofReal_sum,Complex.ofReal_pow,← Finset.mul_sum,
    ← Finset.sum_mul,mul_assoc]

lemma vector_right (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u) (hg : Order A g)
    (v : κ → Occupation d L → Fock β) (hd : Disjoint A B) (ht : LocalOn B T) :
    (∑ p, ⟪vector A B g W w q u v p,T (vector A B g W w q u v p)⟫_ℂ) =
      (mass u:ℂ) * eval (d := d) T (gram v) := by
  have he : Swap.Natural (Swap.sites (d := d) A)ᶜ g T := by
    refine natural_local (Swap.outside _) hg ?_ ht
    intro x hx i
    rw [Finset.mem_compl,Swap.sites_mem]
    exact fun ha => Finset.disjoint_left.mp hd ha hx
  simp only [Fintype.sum_prod_type,vector,wave_right hg he]
  rw [Finset.sum_comm]
  simp_rw [eval_sum]
  rw [eval,eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y' _ => ?_
  by_cases h : T (EuclideanSpace.single Y' 1) Y = 0
  · rw [h,zero_mul,zero_mul,mul_zero]
  have hh : (holesAt (d := d) B Y:ℤ) - pairsAt (d := d) B Y =
      (holesAt (d := d) B Y':ℤ) - pairsAt (d := d) B Y' := charge_entry ht h
  simp only [pair,fun i X => block_right hW hw (hu i X) hh,gram,mass,Complex.ofReal_sum,
    Complex.ofReal_pow,← Finset.sum_mul,← Finset.mul_sum]
  ring

end ExactHubbard.Coherent
