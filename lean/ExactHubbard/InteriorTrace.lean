-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ElectronJoin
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

open Join Leaf

/-- The energy data of the interior and the normalization are
specified before applying the joint isometry. -/
def Presents (A : SetOfSites d L) (f : Ensemble d L)
    (u : ι → Occupation d L → Fock α) : Prop :=
  mass u = 1 ∧ ∀ T : Op d L, LocalOn A T → (eval (d := d) T (gram u)).re = f.avg T

variable {f f' : Ensemble d L}

lemma vector_avg_left (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u) (hg : Order A g)
    (B : SetOfSites d L) (hf : Presents A f u) (hv : mass v = 1) (ht : LocalOn A T) :
    (∑ p, expect T (vector A B g W w q u v p)) = f.avg T := by
  have he := vector_left hW hw hu hg B v ht
  rw [hv,Complex.ofReal_one,mul_one] at he
  rw [← hf.2 T ht,← he,Complex.re_sum]
  rfl

lemma vector_avg_right (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u) (hg : Order A g)
    (hd : Disjoint A B) (hf : Presents B f' v) (h₁ : mass u = 1) (ht : LocalOn B T) :
    (∑ p, expect T (vector A B g W w q u v p)) = f'.avg T := by
  have he := vector_right hW hw hu hg v hd ht
  rw [h₁,Complex.ofReal_one,one_mul] at he
  rw [← hf.2 T ht,← he,Complex.re_sum]
  rfl

/-- Tracing the isometry register preserves every matrix entry
tested by the local number-preserving algebras of both interiors. -/
theorem vector_marginals (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1)
    (hu : Fixed A q u) (hg : Order A g) (hd : Disjoint A B)
    (hf : Presents A f u) (hf' : Presents B f' v) :
    ∃ hn : (∑ p, ‖vector A B g W w q u v p‖^2) = 1,
      let Ξ := ensembleOfFamily (d := d) (vector A B g W w q u v) hn
      Same A Ξ f ∧ Same B Ξ f' := by
  have hn := vector_avg_left hW hw hu hg B hf hf'.1 (T := 1) .one
  simp only [Ensemble.avg,expect_one (d := d),f.unit] at hn
  refine ⟨hn,?_⟩
  dsimp only
  constructor
  · intro S hs T ht
    rw [ensembleOfFamily_avg]
    exact vector_avg_left hW hw hu hg B hf hf'.1 (extend_local ht hs)
  · intro S hs T ht
    rw [ensembleOfFamily_avg]
    exact vector_avg_right hW hw hu hg hd hf' hf.1 (extend_local ht hs)

end ExactHubbard.Coherent
