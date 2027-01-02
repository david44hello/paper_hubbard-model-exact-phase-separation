-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RecordKernel
public import ExactHubbard.SampleRecord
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {n : ℕ} {f : Ensemble d L} {r : Recorded d L n}
    {col : V d L → Bool} {t : ℝ}

lemma holes_total (A : SetOfSites d L) (ζ : TJConf (V d L)) :
    (holes ζ).card = holesAt (d := d) A (emb ζ) + (holes (restrConf Aᶜ ζ)).card := by
  have he : holesAt (d := d) A (emb ζ) = (holes (restrConf A ζ)).card := by
    rw [← occupy_holes A (restrConf A ζ),occupy_restrict]
    unfold holesAt
    congr 1
    exact Finset.filter_congr fun x hx => by simp [Swap.sites_mem,hx]
  rw [he]
  obtain ⟨x,y,rfl⟩ := Tensor.exists_joinT (regionEquiv A) ζ
  have hh : restrConf Aᶜ (Tensor.joinT (regionEquiv A) x y) = y :=
    funext fun i => Tensor.joinT_inr (regionEquiv A) x y i
  rw [restr_join,hh,Tensor.holes_joinT,Tensor.card_joinS]

lemma count_mem (i : FullIdx A f) (ζ : TJConf (V d L))
    (h : recordedAmp A col t f i ζ ≠ 0) :
    (↑(holes ζ).card - i.2.val.card : ℤ) ∈ charges (d := d) A ↥Aᶜ := by
  have he : entryFactor (d := d) A i.2.val (emb ζ) ≠ 0 := by
    intro hz
    simp [recordedAmp,LocalGauge.gauged,twoRecords,erase_entry,hz] at h
  refine Finset.mem_image.mpr
    ⟨(restored i.2.val (emb ζ),holes (restrConf Aᶜ ζ)),Finset.mem_univ _,?_⟩
  dsimp only
  rw [shift_signed he,holes_total A ζ]
  omega

lemma count_sum (i : OuterIdx A f) (E : ↥A.powerset) (ζ η : TJConf (V d L)) :
    (∑ q : Counts A, ⟪recordedSector A col t f ((i,q),E) ζ,
      recordedSector A col t f ((i,q),E) η⟫_ℂ) =
      if (holes ζ).card = (holes η).card then
        ⟪recordedAmp A col t f (i,E) ζ,recordedAmp A col t f (i,E) η⟫_ℂ else 0 := by
  by_cases h : recordedAmp A col t f (i,E) ζ = 0
  · simp [recordedSector,countSlice,h]
  let q : Counts A := ⟨_, count_mem (i,E) ζ h⟩
  have he : ((holes ζ).card:ℤ) = q.val + E.val.card := by dsimp [q]; omega
  rw [Finset.sum_eq_single q]
  · simp only [recordedSector,countSlice,ite_eq_left he]
    split_ifs <;> first | rfl | omega | exact inner_zero_right _
  · intro p _ hp
    have hn : ((holes ζ).card:ℤ) ≠ p.val + E.val.card :=
      fun hc => hp (Subtype.ext (by omega))
    simp only [recordedSector,countSlice,ite_eq_right hn,inner_zero_left]
  simp

theorem sector_form (A : Region d L) (hr : f.RecordedBy r)
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (ht : t*t = 1) (hL : 1 < L)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    SameForm (recordedSector A col t f) (fun i ζ => byNumber (projectedFamily r g) ζ i) := by
  apply form_of_entries
  intro ζ η
  rw [← PiLp.inner_apply,byNumber_inner]
  unfold InputIdx
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hm (i : OuterIdx A f) :
      (∑ q : Counts A, ∑ E : ↥A.powerset, ⟪recordedSector A col t f ((i,q),E) ζ,
        recordedSector A col t f ((i,q),E) η⟫_ℂ) =
      ∑ E : ↥A.powerset, if (holes ζ).card = (holes η).card then
        ⟪recordedAmp A col t f (i,E) ζ,recordedAmp A col t f (i,E) η⟫_ℂ else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun E _ => count_sum i E ζ η
  simp_rw [hm]
  split
  · rename_i he
    rw [← recorded_gram A hr hc ht hL hg ζ η he]
    conv_rhs => rw [Fintype.sum_prod_type]
  simp

end ExactHubbard.Coherent
