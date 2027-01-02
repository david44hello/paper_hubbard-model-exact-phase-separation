-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SectorPair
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

open Join Restore HubbardDoping HubbardCoexistence.Phys.Measurement
open WeakExchange.CellSurface
variable {d : Dim} {L n p l q : ℕ} [NeZero L] [NeZero p]

open Reading
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Fin n → Amp (V d L)} {f' : Bin d L n → Amp (V d L)}

def Resolved (d : Dim) {L n : ℕ} [NeZero L] (f : Fin n → Amp (V d L))
    (f' : Bin d L n → Amp (V d L)) : Prop :=
  ∀ i x, f' i x =
    let j := (Fintype.equivFin (Slots d L × Fin n)).symm i
    if countBin d L (holes x).card = j.1 then f j.2 x else 0

lemma resolve_full (cell : V d L → ι) (ω : ι → HubbardDoping.Spin.Label (V d L))
    (h : Resolved d f f') :
    (fun i => fullHoleAmp cell ω (f' i)) = resolve (fun i => fullHoleAmp cell ω (f i)) := by
  funext i X
  unfold Resolved at h
  let j := (Fintype.equivFin (Slots d L × Fin n)).symm i
  by_cases he : countBin d L X.card = j.1
  · simp [resolve,fullHoleAmp,Body.ampl,toHoleCfg,h,show (Fintype.equivFin (Slots d L × Fin n)).symm i = j from rfl,he]
  simp [resolve,fullHoleAmp,Body.ampl,toHoleCfg,h,show (Fintype.equivFin (Slots d L × Fin n)).symm i = j from rfl,he]

lemma resolve_read (A : SpinMeasurementSetup.ReadCells d L ι) {τ : ℝ}
    (hτ : 0 < τ) (h : Resolved d f f') (s : ↥A.P → ZMod (torusReadWindows τ)) :
    Resolved d ((A.setup hτ f).postRead s) ((A.setup hτ f').postRead s) := by
  intro i x
  let j := (Fintype.equivFin (Slots d L × Fin n)).symm i
  change ((A.setup hτ f').postRead s i).ofLp x =
    if countBin d L (holes x).card = j.1 then ((A.setup hτ f).postRead s j.2).ofLp x else 0
  rw [A.postRead_eq,A.postRead_eq]
  by_cases he : countBin d L (holes x).card = j.1
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : holes x = holes y
    · rw [h i y,← hy,ite_eq_left he]
    rw [readConfMat_eq_zero_of_holes_ne d L τ A.P _ hy,zero_smul,zero_smul]
  rw [ite_eq_right he]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : holes x = holes y
  · rw [h i y,← hy,ite_eq_right he,smul_zero]
  rw [readConfMat_eq_zero_of_holes_ne d L τ A.P _ hy,zero_smul]

def prepared (r : Recorded d L n) (g : TJConf (V d L) → ℝ) (i : Fin n) : Amp (V d L) :=
  WithLp.toLp 2 (r.waves g i)

lemma prepared_eq (r : Recorded d L n) (g : TJConf (V d L) → ℝ) :
    Resolved d (prepared r g) (prepared (numbered r) g) := numbered_wave g r

end ExactHubbard.Coherent
