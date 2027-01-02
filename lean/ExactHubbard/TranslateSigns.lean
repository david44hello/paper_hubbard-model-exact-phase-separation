-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GaugeSectors
public import ExactHubbard.StepRecord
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

open FixedU.Spin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {u v : Finset ι → ℝ} {e : ι ≃ ι}

def permuteSign (e : ι ≃ ι) := pairGauge (stdSign ι) (comapSign e (stdSign ι))

lemma permute_valid (e : ι ≃ ι) : Signs e (permuteSign e) :=
  ⟨pairGauge_sq _ _,fun _ _ _ hb ha => pairGauge_hopAmp _ _ hb ha⟩

lemma signs_match (hu : Signs e u) (hv : Signs e v) (Y X : Finset ι) (hc : X.card = Y.card) :
    u X * v X = u Y * v Y := by
  induction X using WellFounded.induction (measure (fun X : Finset ι => (X \ Y).card)).wf with
  | h X ih =>
    by_cases he : X = Y
    · rw [he]
    obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp
      (show ¬ X ⊆ Y from fun h => he (Finset.eq_of_subset_of_card_le h hc.ge))
    obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp
      (show ¬ Y ⊆ X from fun h => he (Finset.eq_of_subset_of_card_le h hc.le).symm)
    let Z := hopTo b a X
    have hn : b ∉ X.erase a := fun h => hb' (Finset.mem_of_mem_erase h)
    have hZ : Z.card = Y.card := by
      rw [show Z = insert b (X.erase a) from rfl,Finset.card_insert_of_notMem hn,
        Finset.card_erase_add_one ha,hc]
    have hs : Z \ Y ⊂ X \ Y := by
      refine ⟨?_,fun h => ?_⟩
      · intro x hx
        have ⟨hx₁,hx₂⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx₁ with rfl|hx₃
        · contradiction
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx₃,hx₂⟩
      have hh := h (Finset.mem_sdiff.mpr ⟨ha,ha'⟩)
      exact notMem_hopTo (show b ≠ a from fun h => hb' (h.symm ▸ ha)) X (Finset.mem_sdiff.mp hh).1
    have hg := (hu.2 b a X ha hb').symm.trans (hv.2 b a X ha hb')
    have hp : hopAmp (stdSign ι) b a X ≠ 0 := by
      intro h0
      have hh := hopAmp_mul_self (stdSign ι) b a X
      simp [h0] at hh
    exact (ratio_agree (hu.1 X) (hv.1 Z) (mul_right_cancel₀ hp hg)).symm.trans
      (ih Z (Finset.card_lt_card hs) hZ)

lemma permute_insert (e : ι ≃ ι) {a : ι} {X : Finset ι} (h : a ∉ X) :
    jwSign a X * permuteSign e (insert a X) =
      permuteSign e X * jwSign (e a) (X.map e.toEmbedding) := by
  rw [permuteSign,pairGauge_insert _ _ h,Finset.prod_mul_distrib,← jwSign_eq_prod_stdSign,
    jwSign_eq_prod_stdSign (e a),Finset.prod_map]
  change jwSign a X * (_ * (jwSign a X * ∏ k ∈ X, (stdSign ι).sgn (e k) (e a))) = _
  rw [← mul_assoc,mul_comm (jwSign a X),mul_assoc,← mul_assoc (jwSign a X),jwSign_mul_self,
    one_mul]
  rfl

lemma pull_annihilate (e : ι ≃ ι) (a : ι) (ψ : Fock ι) :
    annihilate a (pull e (permuteSign e) ψ) =
      pull e (permuteSign e) (annihilate (e a) ψ) := by
  ext X
  rw [annihilate_apply,pull_apply,pull_apply,annihilate_apply,Finset.map_insert]
  by_cases h : a ∈ X
  · simp [h]
  rw [ite_eq_right h,ite_eq_right (by simp [h]),← mul_assoc,← Complex.ofReal_mul,
    permute_insert _ h,Complex.ofReal_mul,mul_assoc]
  rfl

end ExactHubbard.Coherent
