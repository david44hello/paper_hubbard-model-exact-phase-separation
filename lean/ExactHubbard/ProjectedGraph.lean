-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EraseSector
public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.DropletKinetic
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
variable {d : Dim} {L : ℕ} [NeZero L] {ψ : Vec d L}

def directed (x y : V d L) : Op d L :=
  -∑ σ : Fin 2, create (x,σ) * annihilate (y,σ)

lemma unpinch (hp : ψ ∈ projectedSpace (V d L)) (x y : V d L) :
    expect (bondHopD x y) ψ = expect (directed (d := d) x y) ψ +
      expect (directed (d := d) y x) ψ := by
  have hx : x ∈ ({x,y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x,y} : SetOfSites d L) := by simp
  have h₁ : LocalOn ({x,y} : SetOfSites d L) (directed (d := d) x y) :=
    .neg (.finset_sum _ _ (fun _ _ => .gen hx hy))
  have h₂ : LocalOn ({x,y} : SetOfSites d L) (directed (d := d) y x) :=
    .neg (.finset_sum _ _ (fun _ _ => .gen hy hx))
  rw [← Spin.expect_add,← Spin.proj_expect (directed (d := d) x y + directed (d := d) y x) hp]
  have he : bondHopD (d := d) x y =
      pinchDoublons {x,y} (directed (d := d) x y + directed (d := d) y x) := by
    rw [bondHopD,directed,directed,Finset.sum_add_distrib,neg_add]
  rw [he,expect,pinchDoublons_on_projected (h₁.add h₂).outside hp]
  rfl

def graphSum (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (F : V d L → V d L → ℝ) :=
  ∑ x, ∑ y, if G.Adj x y then F x y else 0

lemma reverse_sum (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (F : V d L → V d L → ℝ) :
    graphSum (d := d) G (fun x y => F y x) = graphSum (d := d) G F := by
  rw [graphSum,graphSum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr (G.adj_comm y x) rfl rfl

lemma graph_expect (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (F : V d L → V d L → Op d L)
    (ψ : Vec d L) : expect (∑ x, ∑ y, if G.Adj x y then F x y else 0) ψ =
      graphSum (d := d) G (fun x y => expect (F x y) ψ) := by
  simp only [Spin.expect_sum,graphSum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp [expect]

lemma hops (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (ψ : Vec d L) :
    expect (hoppingOp G) ψ =
      graphSum (d := d) G (fun x y => expect (directed (d := d) x y) ψ) := by
  rw [← graph_expect (d := d) G (fun x y => directed (d := d) x y) ψ]
  congr 1
  rw [hoppingOp,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by split <;> simp [directed]

lemma graph_tj (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (J : ℝ)
    (hp : ψ ∈ projectedSpace (V d L)) :
    expect (tJOp G J) ψ =
      graphSum (d := d) G (fun x y => expect (directed (d := d) x y) ψ) -
      J / 2 * graphSum (d := d) G (fun x y => expect (singletOp x y) ψ) := by
  rw [← hops (d := d) G ψ,← graph_expect (d := d) G (fun x y => singletOp x y) ψ,
    ← Spin.proj_expect (hoppingOp G) hp]
  simp only [tJOp,compress,expect,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul]

end ExactHubbard.Coherent
