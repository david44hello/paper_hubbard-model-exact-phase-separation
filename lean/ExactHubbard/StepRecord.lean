-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SelfChannel
public import ExactHubbard.RecordKernel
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

open Restore Join
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    {A : SetOfSites d L} (θ : ℝ) (ψ : Vec d L) (W : Op d L)

def probe (x : V d L) (θ : ℝ) (W : Op d L) :=
  let T : Op d L := 1 + ((Real.cos θ-1:ℝ):ℂ) • defect (d := d) x
  LinearMap.adjoint T * W * T + ((Real.sin θ^2:ℝ):ℂ) •
    (LinearMap.adjoint (fillUp x) * W * fillUp x +
      LinearMap.adjoint (removeDown x) * W * removeDown x)

lemma probe_eval (x : V d L) :
    expect (probe (d := d) x θ W) ψ = Join.read (d := d) x θ ψ W := by
  rw [expand]
  simp only [probe,retain,expect,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Module.End.one_apply,inner_add_right,LinearMap.adjoint_inner_right,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul]

lemma probe_cross (x y : V d L) :
    expect (probe (d := d) x θ (channel (d := d) y W)) ψ =
      expect (channel (d := d) y (probe (d := d) x θ W)) ψ := by
  rw [probe_eval,read_after,channel_expect,probe_eval,probe_eval]

lemma partial_cross (x : V d L) (A : Region d L) :
    ∑ i, Restore.mean (d := d) A (branch (d := d) x θ ψ i) W =
      Restore.mean (d := d) A ψ (probe (d := d) x θ W) := by
  induction A using Finset.induction_on generalizing W with
  | empty => simp only [mean_empty,probe_eval]; rfl
  | @insert y A hy ih =>
    simp_rw [mean_next hy]
    rw [ih]
    exact Finset.sum_congr rfl fun _ _ => probe_cross θ _ W x y

lemma mean_all (ψ : Vec d L) (W : Op d L) :
    Restore.mean (d := d) Finset.univ ψ W =
      ∑ D, expect W (Ensemble.eraseBranch (d := d) ψ D) := by
  simp only [Restore.mean,whole,show (Finset.univ : SetOfSites d L).powerset =
    Finset.univ by ext; simp]

variable {n j : ℕ} {r : Recorded d L n} {r' : Recorded d L j} {f : Ensemble d L}

/-- The two orders of erasing and thinning give the same state,
even on general tests with complex matrix entries. -/
theorem step_record (x : V d L) (hr : f.RecordedBy r)
    (hr' : (step x θ f).RecordedBy r') :
    (∑ i, expect W (r'.ψ i)) = ∑ i, Join.read (d := d) x θ (r.ψ i) W := by
  simp_rw [← probe_eval]
  rw [recorded_mean hr',recorded_mean hr]
  let e := (Fintype.equivFin (Fin f.n × Fin 3)).symm
  simp_rw [← mean_all]
  change (∑ i, Restore.mean (d := d) Finset.univ
    (branch (d := d) x θ (f.v (e i).1) (e i).2) W) = _
  rw [Equiv.sum_comp e (fun p => Restore.mean (d := d) Finset.univ
    (branch (d := d) x θ (f.v p.1) p.2) W),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => partial_cross θ (f.v i) W x Finset.univ

end ExactHubbard.Coherent
