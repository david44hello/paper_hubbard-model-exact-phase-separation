-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TranslateBond
public import FixedU.Share
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L]

def MeanOf (f F : Ensemble d L) :=
  ∀ A : Op d L, ∀ A' : V d L → Op d L,
    (∀ t g, shiftSigns (d := d) t g → Transports (shiftO (d := d) t) g A (A' t)) →
    F.avg A = (∑ t, f.avg (A' t)) / torusSites d L

theorem ensemble_mean (f : Ensemble d L) : ∃ F, MeanOf f F := by
  choose g hg using fun t : V d L => Swap.gauge_exists (comapSign (shiftO (d := d) t) (stdSign _))
  have hs (t : V d L) : shiftSigns (d := d) t (g t) := hg t
  let N := (torusSites d L:ℝ)
  have hp : 0 < N := torusSites_pos_real d
  let c := (Real.sqrt N)⁻¹
  have hc : c^2 = N⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt hp.le]
  let v (p : V d L × Fin f.n) : Vec d L :=
    (c:ℂ) • pull (shiftO (d := d) p.1) (g p.1) (f.v p.2)
  have hv : ∑ p, ‖v p‖^2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [v,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hc,
      pull_norm (hs _),← Finset.mul_sum,f.unit,mul_one,Finset.sum_const,sites_card,nsmul_eq_mul]
    change N*N⁻¹ = 1
    exact mul_inv_cancel₀ hp.ne'
  refine ⟨Leaf.ensembleOfFamily v hv,?_⟩
  intro A A' hA
  rw [Leaf.ensembleOfFamily_avg,Fintype.sum_prod_type]
  have he (t : V d L) (i : Fin f.n) : expect A (v (t,i)) = N⁻¹ * expect (A' t) (f.v i) := by
    rw [show v (t,i) = (c:ℂ) • pull (shiftO (d := d) t) (g t) (f.v i) from rfl,
      real_scale,hc,(hA _ _ (hs t)).eval (hs t)]
  simp only [he,← Finset.mul_sum,Ensemble.avg]
  rw [div_eq_inv_mul]

namespace MeanOf
variable {f F : Ensemble d L} (h : MeanOf f F)
include h

lemma empty (x : V d L) :
    F.avg (emptyOp x) = f.avg (localVacancies Finset.univ) / torusSites d L := by
  rw [h _ (fun t => emptyOp (t+x)) (fun _ _ hg => carry_empty hg x),
    localVacancies,avg_sum]
  exact congrArg (fun r : ℝ => r / torusSites d L)
    (Equiv.sum_comp (Equiv.addRight x) (fun y => f.avg (emptyOp y)))

lemma double (x : V d L) :
    F.avg (doubleOp x) = f.avg (D d L) / torusSites d L := by
  rw [h _ (fun t => doubleOp (t+x)) (fun _ _ hg => carry_double hg x),
    D,avg_sum]
  exact congrArg (fun r : ℝ => r / torusSites d L)
    (Equiv.sum_comp (Equiv.addRight x) (fun y => f.avg (doubleOp y)))

lemma bond (U : ℝ) (x y : V d L) :
    link F U x y = (∑ t, link f U (t+x) (t+y)) / torusSites d L := by
  have ht (t : V d L) :
      (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  simp only [link,ht]
  split
  · rw [h _ (fun t => bondEnergy U (t+x) (t+y)) (fun _ _ hg => carry_bond hg U x y),
      ← Finset.mul_sum,mul_div_assoc]
  · simp

lemma term (Z : Interaction d) (U : ℝ) (S : SetOfSites d L) :
    internal F Z U S = (∑ t, internal f Z U (shiftS (d := d) t S)) / torusSites d L := by
  have ht : Covariant (Z.term L) := fun t g hg S =>
    (Space.translate_restrict Z.short t g hg S).add (Space.translate_restrict Z.tail t g hg S)
  unfold internal
  rw [h _ (fun t => Z.term L (shiftS (d := d) t S)) (fun t g hg => ht t g hg S),
    ← Finset.mul_sum,mul_div_assoc]

end MeanOf

end ExactHubbard.Join
