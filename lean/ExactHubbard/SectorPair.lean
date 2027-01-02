-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NumberCost
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate ComplexOrder

open Join Restore HubbardDoping HubbardCoexistence.Phys.Measurement
open WeakExchange.CellSurface
variable {d : Dim} {L n p l q : ℕ} [NeZero L] [NeZero p]

abbrev Bin (d : Dim) (L n : ℕ) [NeZero L] := Fin (Fintype.card (Slots d L × Fin n))

def countBin (d : Dim) (L : ℕ) [NeZero L] (m : ℕ) : Slots d L :=
  ⟨Fintype.card (V d L) - m, Nat.lt_succ_of_le (by simp [Fintype.card_prod]; omega)⟩

def resolve (F : Fin n → Region d L → ℂ) (i : Bin d L n) (X : Region d L) : ℂ :=
  let j := (Fintype.equivFin (Slots d L × Fin n)).symm i
  if countBin d L X.card = j.1 then F j.2 X else 0

theorem resolve_weight (F : Fin n → Region d L → ℂ) :
    holeWeight (resolve F) = holeWeight F := by
  let e := (Fintype.equivFin (Slots d L × Fin n)).symm
  let B (j : Slots d L × Fin n) (X : Region d L) : ℂ :=
    if countBin d L X.card = j.1 then F j.2 X else 0
  change (∑ i, ∑ X, ‖B (e i) X‖^2) = _
  rw [e.sum_comp (fun j => ∑ X, ‖B j X‖^2), Fintype.sum_prod_type, Finset.sum_comm]
  unfold holeWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (countBin d L X.card)]
  · simp [B]
  · intro a _ ha
    simp [B,Ne.symm ha]
  simp

theorem resolve_kernel (s : SignRule (V d L)) (Y : Region d L) (χ : V d L → Spinor)
    (F : Fin n → Region d L → ℂ) :
    unnormHoleGamma s Y χ (resolve F) = unnormHoleGamma s Y χ F := by
  ext i j : 1
  rw [unnormHoleGamma,unnormHoleGamma,Matrix.of_apply,Matrix.of_apply]
  split
  · congr 1
    let e := (Fintype.equivFin (Slots d L × Fin n)).symm
    let B (k : Slots d L × Fin n) (X : Region d L) : ℂ :=
      if countBin d L X.card = k.1 then F k.2 X else 0
    let A (k : Slots d L × Fin n) (X : Region d L) :=
      Body.amp s.sgn (B k) X i.1 * conj (Body.amp s.sgn (B k) X j.1)
    change (∑ t, ∑ X, A (e t) X) = _
    rw [e.sum_comp (fun k => ∑ X, A k X), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hi : i.1 ∈ X
    · simp [A,Body.amp,hi]
    by_cases hj : j.1 ∈ X
    · simp [A,Body.amp,hj]
    rw [Finset.sum_eq_single (countBin d L (X.card+1))]
    · simp [A,Body.amp,B,hi,hj,Finset.card_insert_of_notMem]
    · intro a _ ha
      simp [A,Body.amp,B,hi,Finset.card_insert_of_notMem,Ne.symm ha]
    simp
  rfl

theorem resolve_pair (s : SignRule (V d L)) (Y : Region d L) (χ : V d L → Spinor)
    (hχ : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1) (F : Fin n → Region d L → ℂ) :
    pauliPair s Y χ hχ (resolve F) = pauliPair s Y χ hχ F := by
  have hnorm : normHoleGamma s Y χ (resolve F) = normHoleGamma s Y χ F := by
    unfold normHoleGamma
    rw [resolve_weight,resolve_kernel]
  have he := congrArg (fun M : {A : Kernel d L // A.PosSemidef} =>
    Classical.choose (posSemidef_exists_herm_sqrt' M.2))
    (Subtype.ext hnorm :
      (⟨_, normHoleGamma_posSemidef s Y χ (resolve F)⟩ : {A : Kernel d L // A.PosSemidef}) =
      ⟨_,normHoleGamma_posSemidef s Y χ F⟩)
  unfold pauliPair
  congr 1

lemma numbered_wave (g : TJConf (V d L) → ℝ) (r : Recorded d L n) (i : Bin d L n)
    (x : TJConf (V d L)) :
    (numbered r).waves g i x =
      let j := (Fintype.equivFin (Slots d L × Fin n)).symm i
      if countBin d L (holes x).card = j.1 then r.waves g j.2 x else 0 := by
  have h : slot d (emb x) = countBin d L (holes x).card := by
    apply Fin.ext
    change (emb x).card = Fintype.card (V d L) - (holes x).card
    have := card_emb x
    omega
  simp [Recorded.waves,LocalGauge.gauged,numbered,numberedComponents,h,mul_ite]

end ExactHubbard.Coherent
