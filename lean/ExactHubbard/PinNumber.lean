-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftRecords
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

abbrev Slots (d : Dim) (L : ℕ) [NeZero L] := Fin (Fintype.card (V d L × Fin 2) + 1)

def slot (d : Dim) {L : ℕ} [NeZero L] (X : Occupation d L) : Slots d L :=
  ⟨X.card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

def numberedComponents (r : Recorded d L n) (p : Slots d L × Fin n) : Vec d L :=
  WithLp.toLp 2 fun X => if slot d X = p.1 then r.ψ p.2 X else 0

lemma numbered_norm (r : Recorded d L n) :
    ∑ p, ‖numberedComponents r p‖^2 = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) r.unit
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun X _ => by
    rw [Finset.sum_eq_single (slot d X)]
    · simp [numberedComponents]
    · intro p _ hp; simp [numberedComponents,Ne.symm hp]
    simp

def numbered (r : Recorded d L n) : Recorded d L (Fintype.card (Slots d L × Fin n)) where
  ψ i := numberedComponents r ((Fintype.equivFin _).symm i)
  projected i := by
    intro X hx
    simp [numberedComponents,fun j => r.projected j X hx]
  unit := ((Fintype.equivFin _).symm.sum_comp (fun p => ‖numberedComponents r p‖^2)).trans
    (numbered_norm r)

lemma numbered_sectors (r : Recorded d L n) (g : TJConf (V d L) → ℝ) :
    SectorMixture (projectedFamily (numbered r) g) := by
  intro i
  let p := (Fintype.equivFin (Slots d L × Fin n)).symm i
  refine ⟨Fintype.card (V d L) - p.1.val,fun ζ hζ => ?_⟩
  have he : slot d (emb ζ) ≠ p.1 := by
    intro h
    have hh : (emb ζ).card = p.1.val := congrArg Fin.val h
    have ht := card_emb ζ
    omega
  change (g ζ:ℂ) * numberedComponents r p (emb ζ) = 0
  simp [numberedComponents,he]

lemma numbered_gram (r : Recorded d L n) (g : TJConf (V d L) → ℝ) (a b : TJConf (V d L)) :
    ⟪projectedFamily (numbered r) g a,projectedFamily (numbered r) g b⟫_ℂ =
      ⟪byNumber (projectedFamily r g) a,byNumber (projectedFamily r g) b⟫_ℂ := by
  rw [byNumber_inner]
  split
  · rename_i he
    have hh : slot d (emb b) = slot d (emb a) := by
      have ha := card_emb a
      have hb := card_emb b
      exact Fin.ext (show (emb b).card = (emb a).card by omega)
    rw [PiLp.inner_apply,PiLp.inner_apply]
    let e := (Fintype.equivFin (Slots d L × Fin n)).symm
    change (∑ i, pairEntry g a b (numberedComponents r (e i))) = _
    rw [e.sum_comp (fun p => pairEntry g a b (numberedComponents r p)),
      Fintype.sum_prod_type,Finset.sum_eq_single (slot d (emb a))]
    · simp [pairEntry,LocalGauge.gauged,numberedComponents,hh,projectedFamily,Recorded.waves]
    · intro p _ hp
      simp [pairEntry,LocalGauge.gauged,numberedComponents,Ne.symm hp]
    simp
  exact (numbered_sectors r g).inner (by assumption)

lemma numbered_records (hr : f.RecordedBy r) (g : TJConf (V d L) → ℝ) :
    Records g f (projectedFamily (numbered r) g) :=
  ⟨_,r,hr,numbered_gram r g⟩

lemma numbered_moved (r : Recorded d L n) (hu : shiftSigns (d := d) t u) :
    movedRecord (numbered r) hu = numbered (movedRecord r hu) := by
  have he (X : Occupation d L) :
      slot d (X.map (shiftO (d := d) t).toEmbedding) = slot d X := Fin.ext (Finset.card_map _)
  suffices h : (movedRecord (numbered r) hu).ψ = (numbered (movedRecord r hu)).ψ by
    exact congrArg (fun w => w) (by
      generalize movedRecord (numbered r) hu = v at *
      generalize numbered (movedRecord r hu) = z at *
      cases v; cases z; simp_all)
  funext i
  ext X
  simp only [movedRecord,numbered,numberedComponents,pull_apply,WithLp.ofLp_toLp,he,mul_ite,mul_zero]

lemma numbered_shift (hu : shiftSigns (d := d) t u) (hr : f.RecordedBy r)
    (g : TJConf (V d L) → ℝ) :
    Records g (moved f t) (projectedFamily (movedRecord (numbered r) hu) g) := by
  obtain ⟨k,v,hv,hh⟩ := record_shift t hu hr g
  rw [numbered_moved]
  exact ⟨k,v,hv,fun a b => (numbered_gram _ _ a b).trans (hh a b)⟩

end ExactHubbard.Coherent
