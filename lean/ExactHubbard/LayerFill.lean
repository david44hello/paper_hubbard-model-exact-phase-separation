-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerRegister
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
variable {ζ : Type} [Fintype ζ]

open Join Leaf

namespace LayerMap

variable {C : SetOfSites d L} (D : LayerMap C δ ζ)

def insertLayer (g : Occupation d L → ℝ)
    (F : ι × κ × Finset δ × Occupation d L → Vec d L)
    (t : ι × κ × Occupation d L × ζ × Occupation d L) : Vec d L :=
  D.applyTo g (fun j => F (t.1,t.2.1,j,t.2.2.1)) t.2.2.2.1 t.2.2.2.2

omit [DecidableEq δ] in
lemma inserted_mean (hg : Order C g) (F : ι × κ × Finset δ × Occupation d L → Vec d L)
    (hs : S ⊆ C) (ht : LocalOn S T) :
    (∑ t, expect T (D.insertLayer g F t)) = ∑ p, expect T (F p) := by
  simp only [Fintype.sum_prod_type,insertLayer]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset δ)))]
  exact Finset.sum_congr rfl fun Z _ => D.retained hg (fun k => F (i,j,k,Z)) hs ht

omit [DecidableEq δ] in
lemma inserted_unit (hg : Order C g) {F : ι × κ × Finset δ × Occupation d L → Vec d L}
    (hn : (∑ p, ‖F p‖^2) = 1) :
    (∑ p, ‖D.insertLayer g F p‖^2) = 1 := by
  have h := D.inserted_mean hg F (Finset.Subset.refl C) (T := 1) .one
  simpa only [expect_one (d := d),hn] using h

omit [DecidableEq δ] in
lemma inserted_single (F : ι × κ × Finset δ × Occupation d L → Vec d L)
    (hn : (∑ p, ‖D.insertLayer g F p‖^2) = 1)
    {x : V d L} (hx : x ∉ C) :
    (ensembleOfFamily (d := d) (D.insertLayer g F) hn).avg (doubleOp x) = 0 := by
  rw [ensembleOfFamily_avg]
  exact Finset.sum_eq_zero fun t _ => by rw [expect,insertLayer,D.double_zero _ _ _ _ hx]; simp

end LayerMap

/-- Fill the layer with a spin assignment, keeping the isometry's
residual index and the two exterior records. -/
theorem filled_marginals {f f' : Ensemble d L} {g' : Occupation d L → ℝ}
    (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (hu : Fixed A q u) (hg : Order A g)
    (hd : Disjoint A B) (hf : Presents A f u) (hf' : Presents B f' v)
    (D : LayerMap (A ∪ B) δ ζ) (hg' : Order (A ∪ B) g') :
    let F := D.insertLayer g' (vector A B g W w q u v)
    ∃ hn : (∑ p, ‖F p‖^2) = 1,
      let Ξ := ensembleOfFamily (d := d) F hn
      Same A Ξ f ∧ Same B Ξ f' ∧ ∀ x ∉ A ∪ B, Ξ.avg (doubleOp x) = 0 := by
  intro F
  obtain ⟨hn,h₁,h₂⟩ := vector_marginals hW hw hu hg hd hf hf'
  refine ⟨D.inserted_unit hg' hn,?_⟩
  dsimp only
  refine ⟨?_,?_,fun x hx => D.inserted_single _ _ hx⟩
  · intro S hs T ht
    rw [← h₁ S hs T ht,ensembleOfFamily_avg,ensembleOfFamily_avg]
    exact D.inserted_mean hg' _ (hs.trans Finset.subset_union_left) ht
  intro S hs T ht
  rw [← h₂ S hs T ht,ensembleOfFamily_avg,ensembleOfFamily_avg]
  exact D.inserted_mean hg' _ (hs.trans Finset.subset_union_right) ht

end ExactHubbard.Coherent
