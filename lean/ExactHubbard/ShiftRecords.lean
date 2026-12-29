-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftErase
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

open FixedU.Spin Restore Join
variable {d : Dim} {L n : ℕ} [NeZero L] {t : V d L}
  {g : TJConf (V d L) → ℝ} {u : Occupation d L → ℝ} {f : Ensemble d L}
  {r : Recorded d L n}

lemma sum_record {α : Type} [AddCommMonoid α] (hr : f.RecordedBy r) (P : Vec d L → α) :
    (∑ i, P (r.ψ i)) = ∑ j, ∑ D, P (Ensemble.eraseBranch (d := d) (f.v j) D) := by
  obtain ⟨e,he⟩ := hr
  simp_rw [he]
  exact (e.sum_comp (fun p => P (Ensemble.eraseBranch (d := d) (f.v p.1) p.2))).trans
    (Fintype.sum_prod_type _)

lemma move_product (hu : shiftSigns (d := d) t u) (g : TJConf (V d L) → ℝ)
    {a b : TJConf (V d L)} (he : (holes a).card = (holes b).card) (ψ : Vec d L) :
    pairEntry g a b (pull (shiftO (d := d) t) (canonical t) ψ) =
    pairEntry g a b (pull (shiftO (d := d) t) u ψ) := by
  have hp := permute_valid (shiftO (d := d) t)
  have hc : (emb a).card = (emb b).card := by
    have ha := card_emb a
    have hb := card_emb b
    omega
  have hh : canonical (d := d) t (emb a) * canonical (d := d) t (emb b) = u (emb a) * u (emb b) :=
    ratio_agree (hu.1 _) (hp.1 _) (signs_match hp hu _ _ hc)
  have hh' := congrArg Complex.ofReal hh
  simp only [Complex.ofReal_mul] at hh'
  simp only [pairEntry,LocalGauge.gauged,pull_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  linear_combination
    ((g a:ℂ) * g b * ψ ((emb b).map (shiftO (d := d) t).toEmbedding) *
      conj (ψ ((emb a).map (shiftO (d := d) t).toEmbedding))) * hh'

lemma move_entry (hu : shiftSigns (d := d) t u) (g : TJConf (V d L) → ℝ)
    {a b : TJConf (V d L)} (he : (holes a).card = (holes b).card)
    (ψ : Vec d L) (D : Region d L) :
    pairEntry g a b (Ensemble.eraseBranch (d := d) (pull (shiftO (d := d) t) (canonical t) ψ) D) =
    pairEntry g a b (pull (shiftO (d := d) t) u (Ensemble.eraseBranch (d := d) ψ (shiftS t D))) := by
  rw [← move_product hu g he]
  rcases move_erase t D ψ with h|h
  · rw [h]
  rw [h]
  simp [pairEntry,LocalGauge.gauged]

lemma record_shift (t : V d L) {u : Occupation d L → ℝ} (hu : shiftSigns (d := d) t u)
    (hr : f.RecordedBy r) (g : TJConf (V d L) → ℝ) :
    Records g (moved f t) (byNumber (projectedFamily (movedRecord r hu) g)) := by
  obtain ⟨k,s,hs⟩ := Leaf.recorded_exists (moved f t)
  refine ⟨k,s,hs,fun a b => ?_⟩
  rw [byNumber_inner,byNumber_inner]
  split
  · rename_i he
    rw [PiLp.inner_apply,PiLp.inner_apply]
    change (∑ i, pairEntry g a b (pull (shiftO (d := d) t) u (r.ψ i))) =
      ∑ i, pairEntry g a b (s.ψ i)
    rw [sum_record hr (fun v => pairEntry g a b (pull (shiftO (d := d) t) u v)),
      sum_record hs (pairEntry g a b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (shiftS (d := d) t) (fun D =>
      pairEntry g a b (pull (shiftO (d := d) t) u (Ensemble.eraseBranch (d := d) (f.v j) D)))]
    exact Finset.sum_congr rfl fun D _ => (move_entry hu g he (f.v j) D).symm
  rfl

lemma projected_unit (hg : ∀ ζ, g ζ * g ζ = 1) (r : Recorded d L n) :
    nsq (projectedFamily r g) = 1 := by
  unfold nsq
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) r.unit
  exact LocalGauge.nsq_gauged hg (r.projected i)

lemma counted_unit (hg : ∀ ζ, g ζ * g ζ = 1) (r : Recorded d L n) :
    nsq (byNumber (projectedFamily r g)) = 1 :=
  (byNumber_nsq _).trans (projected_unit hg r)

end ExactHubbard.Coherent
