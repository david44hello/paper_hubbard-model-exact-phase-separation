-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowSurface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf
variable {L r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U : ℝ} {ψ : Vec d L}

lemma collar_card_price (U : ℝ) (s : G.Record) (hr : 1 ≤ r) (hn : ‖ψ‖ = 1) :
    ((G.collar s r).card:ℝ) ≤ collarFactor d r * G.payment U s ψ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun X _ =>
    mul_le_mul_of_nonneg_left (G.collar_bound U s X hr) (sq_nonneg ‖ψ X‖)
  rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at h
  unfold payment collarFactor
  rw [Finset.mul_sum]
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => by ring)

lemma sparse_area (U : ℝ) (s : G.Record) (hn : ‖ψ‖ = 1) :
    ((surfaceCubes d G.q (G.sparse s)).card:ℝ) ≤ collarFactor d 13 * G.payment U s ψ :=
  (Nat.cast_le.mpr (G.surface_card s .void (by decide : 3 ≤ 10))).trans
    (G.collar_card_price U s (by decide) hn)

lemma shifted_volume (U : ℝ) {T : SetOfSites d L} (ht : T ⊆ G.centers 0) (t : Draw d G.q) :
    regionVol (d := d) U (shift (d := d) (T.biUnion (cube G.q)) t) =
      G.scale U 0 ^ d.toNat * T.card := by
  rw [G.centers_zero] at ht
  have hd : Set.PairwiseDisjoint (↑T : Set (V d L)) (cube G.q) :=
    fun _ hx _ hy hne => Whitney.disjoint_cube_of_ne_corners G.grid.divides (ht hx) (ht hy) hne
  rw [regionVol,shift,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    Finset.card_biUnion hd]
  simp_rw [cube_card G.q (Nat.le_of_dvd (NeZero.pos L) G.grid.divides)]
  rw [Finset.sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,scale,sideAt,G.base,one_mul,div_pow]
  ring

lemma sparse_card (s : G.Record) :
    ((G.centers 0).filter fun x => G.kind s x = .void).card ≤
      (G.core s .void 10).card + (G.collar s 10).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hx
  by_cases hn : x ∈ G.collar s 10
  · exact Finset.mem_union_right _ hn
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨by rwa [G.centers_zero] at ha,G.away_core ha hk hn⟩)

lemma sparse_volume (hu : 0 < U) (s : G.Record) (hn : ‖ψ‖ = 1) (P : Law (Draw d G.q)) :
    G.lowVolume U s - collarFactor d 10 * G.scale U 0 ^ d.toNat * G.payment U s ψ ≤
      P.mean (fun t => regionVol (d := d) U (shift (d := d) (G.sparse s) t)) := by
  have he (t : Draw d G.q) : regionVol (d := d) U (shift (d := d) (G.sparse s) t) =
      G.scale U 0 ^ d.toNat * (G.core s .void 10).card :=
    G.shifted_volume U (G.centers_core s .void 10) t
  simp_rw [he,Law.mean_const]
  have hc : (((G.centers 0).filter fun x => G.kind s x = .void).card:ℝ) ≤
      ((G.core s .void 10).card:ℝ) + (G.collar s 10).card := by exact_mod_cast G.sparse_card s
  have hp := hc.trans (add_le_add_right (G.collar_card_price U s (by decide : 1 ≤ 10) hn) _)
  unfold lowVolume
  linarith only [mul_le_mul_of_nonneg_left hp (pow_pos (G.positive_scale hu 0) d.toNat).le]

end ExactHubbard.Layout
