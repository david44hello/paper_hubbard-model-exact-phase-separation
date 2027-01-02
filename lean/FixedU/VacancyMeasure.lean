-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Physical
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L j : ℕ} [NeZero L] {ψ : Vec d L}

/-- Total weight, over all translated cubes, of the selected vacancy window. -/
def windowWeight (q : ℕ) (u r : ℝ) (ψ : Vec d L) : ℝ :=
  ∑ z : V d L, eventMass ψ (fun X => vacantCount (d := d) q z X - u) r

def vacancyMask (q : ℕ) (u r : ℝ) (z : V d L) (S : SetOfSites d L) : ℝ :=
  if |((cube q z ∩ S).card : ℝ) - u| ≤ r then 1 else 0

theorem windowWeight_eq (q : ℕ) (u r : ℝ) (ψ : Vec d L) :
    windowWeight (d := d) q u r ψ =
      ∑ z : V d L, ‖maskHoles (d := d) (vacancyMask (d := d) q u r z) ψ‖^2 := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hset : cube q z ∩ vacant (d := d) X =
      (cube q z).filter fun x => (x,0) ∉ X ∧ (x,1) ∉ X := by
    ext x
    simp [vacant]
  simp only [vacantCount, maskHoles, WithLp.ofLp_toLp, vacancyMask, hset]
  split <;> rename_i ht <;> simp [ht]

lemma mask_remove (w : SetOfSites d L → ℝ) (x : V d L) (j : ℕ) (ψ : Vec d L) :
    maskHoles (d := d) w (removeComponent j x ψ) =
      removeComponent j x (maskHoles (d := d) w ψ) := by
  ext X
  simp only [maskHoles, WithLp.ofLp_toLp, removeComponent, PiLp.smul_apply, smul_eq_mul,
    removeDown_apply]
  split
  · rename_i hx
    rw [vacant_insert_down hx.1]
    ring
  · simp

theorem window_remove (q : ℕ) (u r : ℝ) (hc : Charge (d := d) (j+1) ψ) :
    ∑ x : V d L, windowWeight (d := d) q u r (removeComponent j x ψ) =
      windowWeight (d := d) q u r ψ := by
  simp only [windowWeight_eq, mask_remove]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => sum_norm_sq_removeComponent ?_
  intro X hX
  simp [maskHoles,hc X hX]

lemma mask_slice (w : SetOfSites d L → ℝ) (ψ : Vec d L) (i : Fin (torusSites d L + 1)) :
    maskHoles (d := d) w (slice (d := d) ψ i) =
      slice (d := d) (maskHoles (d := d) w ψ) i := by
  ext X
  simp only [maskHoles, slice, WithLp.ofLp_toLp]
  split <;> simp

theorem window_slice (q : ℕ) (u r : ℝ) (ψ : Vec d L) :
    ∑ i, windowWeight (d := d) q u r (slice (d := d) ψ i) =
      windowWeight (d := d) q u r ψ := by
  simp only [windowWeight_eq, mask_slice]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => sum_mass_slice _

theorem window_zero (q : ℕ) (u r : ℝ) :
    windowWeight (d := d) q u r (0 : Vec d L) = 0 := by
  simp [windowWeight,eventMass]

theorem sector_room {h : ℕ} (hp : ψ ∈ sectorH d L h) (hc : Charge (d := d) (j+1) ψ)
    (hne : ψ ≠ 0) : h+1 ≤ torusSites d L := by
  by_contra hbad
  apply hne
  ext X
  change ψ X = 0
  by_cases he : X.card = torusSites d L - h
  · apply hc
    have := two_mul_doublons_le_card (d := d) X
    omega
  · exact hp X he

end FixedU
