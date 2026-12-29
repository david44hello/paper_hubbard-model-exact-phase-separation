-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteChannel
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x y z : V d L}

lemma inserted (x : V d L) (ψ : Vec d L) :
    defect (d := d) x (fillUp x ψ) = 0 ∧ defect (d := d) x (removeDown x ψ) = 0 := by
  constructor <;> ext X <;> rw [defect_apply,occupancy_pair]
  · rw [fillUp_apply]
    split_ifs <;> simp_all
  · rw [removeDown_apply]
    split_ifs <;> simp_all

lemma touches (hne : x ≠ y) (hz : z = x ∨ z = y) (ψ : Vec d L) :
    defect (d := d) z (bondHopD (d := d) x y ψ) +
      bondHopD (d := d) x y (defect (d := d) z ψ) = bondHopD (d := d) x y ψ := by
  ext X
  rw [PiLp.add_apply,defect_apply,hop_action _ hne,hop_action _ hne,defect_apply,swapped_count]
  by_cases h : moves (d := d) X x y ∨ moves (d := d) X y x
  · rcases hz with rfl|rfl <;> rcases h with h|h <;>
      simp [h.1,h.2]
  · have he : phase (d := d) X x y = 0 := norm_eq_zero.mp (by
      rw [phase_norm,ite_eq_right (not_or.mp h).1,ite_eq_right (not_or.mp h).2,add_zero])
    simp [he]

lemma no_cross (hne : x ≠ y) (hz : z = x ∨ z = y) {ψ : Vec d L}
    (he : defect (d := d) z ψ = 0 ∨ defect (d := d) z ψ = ψ) :
    expect (bondHopD (d := d) x y) ψ = 0 := by
  let A := bondHopD (d := d) x y
  have ht : defect (d := d) z (A ψ) + A (defect (d := d) z ψ) = A ψ := touches hne hz ψ
  have hi := congrArg (fun w => (⟪ψ,w⟫_ℂ).re) ht
  rw [inner_add_right,← symm z,Complex.add_re] at hi
  change (⟪ψ,A ψ⟫_ℂ).re = 0
  rcases he with he|he <;> rw [he] at hi <;>
    (try simp only [map_zero,inner_zero_left,inner_zero_right,Complex.zero_re] at hi) <;>
    linarith only [hi]

lemma on_hop (hne : x ≠ y) (hz : z = x ∨ z = y) (θ : ℝ) (ψ : Vec d L) :
    read (d := d) z θ ψ (bondHopD x y) =
      Real.cos θ * expect (bondHopD x y) ψ := by
  let A := bondHopD (d := d) x y
  have ht : defect (d := d) z (A ψ) + A (defect (d := d) z ψ) = A ψ := touches hne hz ψ
  have hi := congrArg (fun w => (⟪ψ,w⟫_ℂ).re) ht
  rw [inner_add_right,← symm z,Complex.add_re] at hi
  have hz₀ := no_cross hne hz (Or.inr (idem (d := d) z ψ))
  unfold expect at hz₀
  rw [expand,no_cross hne hz (Or.inl (inserted (d := d) z ψ).1),
    no_cross hne hz (Or.inl (inserted (d := d) z ψ).2)]
  simp only [retain,expect,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,hz₀]
  unfold A at hi
  linarith only [hi,congrArg (fun a : ℝ => Real.cos θ * a) hi]

end ExactHubbard.Join
