-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ThreeSite
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P Q : Series d}
  {A B : Family d L} {U c C C₀ κ : ℝ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

/-- The finite collection of calculations involving only the
nearest-neighbor hopping and its commutator. -/
structure BondData (Q : Series d) (U C₀ : ℝ) (L : ℕ) [NeZero L] : Prop where
  recipe : Agrees Q (second d L U)
  diagonal : SameBond d L U
  cross : CrossBond d L U C₀

def accuracy (c C : ℝ) := 6*C/c^4

lemma fourth_rate (hU : 1 < U) (hc : 0 < c) (hC : 0 < C) (hk : c/Real.log U ≤ κ) :
    24 / κ^4 * (C / U^2) ≤ accuracy c C * (Real.log U ^ 4 / U) * exchangeJ U := by
  have hu : 0 < U := by linarith
  have hl := Real.log_pos hU
  have hv := div_pos hc hl
  apply le_trans (b := 24 / (c/Real.log U)^4 * (C / U^2))
  · gcongr
  · unfold accuracy exchangeJ
    exact le_of_eq (by field_simp; ring)

theorem admissible (hP : Shapes P) (hQ : Shapes Q)
    (hr : 3 ≤ r) (hr' : (r:ℝ) ≤ Real.sqrt (polaronR d U))
    (h0 : 0 ≤ C₀) (hU : 1 < U) (hc : 0 < c) (hC : 0 < C) (hk : c/Real.log U ≤ κ)
    (hdata : ∀ L : ℕ, ∀ [NeZero L], 2*r < L → IsEvenTorusSize L →
      BondData Q U C₀ L ∧ ∃ (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A B : Family d L),
        Agrees P A ∧ Dressed Y A B U c C κ n) :
    (model r P Q).Admissible (exchangeJ U) C₀ (accuracy c C * (Real.log U ^ 4/U)) := by
  refine ⟨?_,(Fits.mono (hQ.fits 3) hr).append (remainder_fits hP hQ r),?_⟩
  · rw [show 4/exchangeJ U = U from exchange_of_inverse U]
    exact hr'
  intro L inst hL ht
  change 2*r < L at hL
  obtain ⟨hbond,Y,A,B,ha,hd⟩ := hdata L hL ht
  have hlt : r < L := by omega
  have heq (S : SetOfSites d L) :
      (model r P Q).rest S = compress (d := d) (keep r (A-second d L U) S) :=
    congrArg (compress (d := d)) (remainder_local hP hQ ha hbond.recipe hlt S)
  constructor
  · intro S
    obtain ⟨hs,hf,hb⟩ := first_control hQ hbond.recipe hr hlt h0 (by linarith) hbond.cross P S
    rw [heq]
    exact ⟨hs,hd.remainder_symmetric r S,hf,keep_supported hP hQ ha hbond.recipe hlt S,hb⟩
  · intro x
    have hkp := (div_pos hc (Real.log_pos hU)).trans_le hk
    exact (hd.fourth hkp hP hQ ha hbond.recipe hlt x).trans (fourth_rate hU hc hC hk)

end BeforeCut

end FixedU
