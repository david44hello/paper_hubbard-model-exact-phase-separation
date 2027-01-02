-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TripleRemoval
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {α β γ δ η ξ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ] [Fintype ι] [Fintype κ]
    (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)

def ordered (A : SetOfSites d L) := orderSign (Swap.sites (d := d) A)

def raw (B : SetOfSites d L) (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ)
    (w : Fock γ) (D : Spins (A ∪ B) δ ξ)
    (u : Occupation d L → Fock α) (v : Occupation d L → Fock β)
    (t : Finset η × ξ) : Tri d L :=
  fun X Y Z => D.fill (secondQuant W (fockWedge
    (fockWedge (parityPow (holesAt (d := d) B Y) (u X)) (v Y)) w)) Z t

lemma fill_smul {C : SetOfSites d L} (P : Spins C δ ξ) (z : ℂ) (ψ : Fock (δ ⊕ η))
    (Z : Occupation d L) (t : Finset η × ξ) :
    P.fill (z • ψ) Z t = z * P.fill ψ Z t := by
  simp only [Spins.fill,WithLp.ofLp_toLp,unwrapWedge_smul,mul_assoc]

omit [Fintype ι] [Fintype κ] in
lemma vacuum_vector (q : ι → ℤ) (i : ι) (j : κ) (X : Occupation d L) :
    (WithLp.toLp 2 (fun m => vector A B (ordered (d := d) A) W w q u v (i,j,m,∅) X) :
      Fock (δ ⊕ η)) =
      (ordered (d := d) A X:ℂ) •
        pair A B W w q u v i j (X ∩ Swap.sites A) (X \ Swap.sites A) := by
  ext m
  change cross (Swap.sites (d := d) A) (orderSign (Swap.sites A))
    (fun R S => pair A B W w q u v i j R S m) ∅ X = _
  rw [vacuum_cross]; rfl

omit [Fintype ι] [Fintype κ] in
lemma triple_amplitude (q : ι → ℤ) (i : ι) (j : κ) (t : Finset η × ξ) :
    (D.layerMap η).insertLayer (ordered (d := d) (A ∪ B))
      (vector A B (ordered (d := d) A) W w q u v) (i,j,∅,t,∅) =
    triple A B (graded A B (q i) (raw B W w D (u i) (v j) t)) := by
  rw [LayerMap.insertLayer,LayerMap.applyTo,wave,triple]
  change sew (Swap.sites (d := d) (A ∪ B)) (fun X Z =>
    D.fill (WithLp.toLp 2 fun m =>
      vector A B (ordered (d := d) A) W w q u v (i,j,m,∅) X) Z t) = _
  congr 1
  funext X Z
  rw [vacuum_vector,fill_smul,pair,block_raw,fill_smul,sew,vacuum_cross]
  rfl

end ExactHubbard.Coherent
