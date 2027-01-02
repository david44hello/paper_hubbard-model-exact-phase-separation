-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.OuterRows
public import ExactHubbard.ExchangeMeasure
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
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}

lemma sew_split (A : SetOfSites d L) (ψ : Vec d L) :
    sew (Swap.sites (d := d) A) (fun X Y => separate A (ordered (d := d) A) ψ X Y) = ψ := by
  ext X
  unfold ordered
  rw [sew,vacuum_cross,separate_formula,ite_eq_left ⟨Finset.inter_subset_right,Finset.sdiff_disjoint⟩]
  have h : (X ∩ Swap.sites A) ∪ (X \ Swap.sites A) = X := by
    ext; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
  rw [h,← mul_assoc,← Complex.ofReal_mul,order_sq,Complex.ofReal_one,one_mul]

lemma split_cut {E : SetOfSites d L} (he : E ⊆ A) (ψ : Vec d L) (ζ : TJConf (V d L)) :
    let X := emb ζ ∩ Swap.sites A
    let Y := emb ζ \ Swap.sites A
    entryFactor (d := d) A E X * separate A (ordered (d := d) A) ψ (restored E X) Y =
      (ordered (d := d) A (emb ζ) : ℂ) * erase (d := d) A E ψ (emb ζ) := by
  intro X Y
  have h := erase_left (Finset.Subset.refl A) he
    (fun X Y => separate A (ordered (d := d) A) ψ X Y)
  rw [sew_split] at h
  rw [h,sew,vacuum_cross,erase_entry,WithLp.ofLp_toLp]
  unfold ordered
  rw [← mul_assoc,← Complex.ofReal_mul,order_sq,Complex.ofReal_one,one_mul]

lemma cut_splice {E : SetOfSites d L} (he : E ⊆ A) (ψ : Vec d L)
    (a : TJConf ↥A) (b : TJConf ↥Aᶜ) :
    let X := occupy (d := d) A a
    let Y := occupy (d := d) Aᶜ b
    entryFactor (d := d) A E X * separate A (ordered (d := d) A) ψ (restored E X) Y =
      (ordered (d := d) A (emb (splice A a b)) : ℂ) *
        erase (d := d) A E ψ (emb (splice A a b)) := by
  have ha : occupy (d := d) A a = emb (splice A a b) ∩ Swap.sites A := by
    exact (congrArg (occupy (d := d) A) (restr_join A a b).symm).trans (occupy_restrict A _)
  have hb : occupy (d := d) Aᶜ b = emb (splice A a b) \ Swap.sites A := by
    have he' : restrConf Aᶜ (splice A a b) = b :=
      funext fun i => Tensor.joinT_inr (regionEquiv A) a b i
    refine (congrArg (occupy (d := d) Aᶜ) he'.symm).trans ((occupy_restrict Aᶜ _).trans ?_)
    ext ⟨x,i⟩; simp [Swap.sites_mem]
  dsimp only
  rw [ha,hb]
  exact split_cut he ψ _

variable (A : Region d L) (ε : V d L → Bool) (t : ℝ) (f : Ensemble d L)

abbrev FullIdx (A : Region d L) (f : Ensemble d L) := OuterIdx A f × ↥A.powerset

def twoRecords (i : FullIdx A f) := erase (d := d) A i.2.val (outerVec A f i.1)

def recordedAmp (i : FullIdx A f) :=
  LocalGauge.gauged (singleGauge (d := d) A ε t) (twoRecords A f i)

theorem outer_identify (i : FullIdx A f) (a : TJConf ↥A) (b : TJConf ↥Aᶜ) :
    let X := occupy (d := d) A a
    (interiorSign (d := d) ε t A a:ℂ) *
        (entryFactor A i.2.val X * outerRows A ε t f i.1 (restored i.2.val X) b) =
      (regionGauge A (splice A a b) : ℂ) * recordedAmp A ε t f i (splice A a b) := by
  intro X
  rw [outerRows,mul_left_comm (entryFactor _ _ _),
    cut_splice (Finset.mem_powerset.mp i.2.property),
    recordedAmp,LocalGauge.gauged,← mul_assoc (regionGauge _ _ : ℂ),← Complex.ofReal_mul]
  have he := single_factor (d := d) A ε t a b
  dsimp only at he
  unfold splice twoRecords
  rw [he]
  push_cast
  ring

end ExactHubbard.Coherent
