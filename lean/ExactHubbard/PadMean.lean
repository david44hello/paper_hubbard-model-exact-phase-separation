-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SparsePad
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore CellSurface
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {U b c₅ : ℝ} {ψ : Vec d L}

def draws : Law (Draw d G.q) :=
  shiftProdLaw (uniformShiftWeights_valid d.toNat G.grid.positive)

lemma draws_product : ProductLaw (d := d) G.draws 1 := by
  have h := uniformShiftWeights_valid d.toNat G.grid.positive
  exact ⟨_,fun i k => ⟨h.nonneg i k,h.le_bound i k⟩,h.sum_one,fun _ => rfl⟩

def padFactor (d : Dim) := stripFactor d * (21 * (d.toNat:ℝ))

lemma pad_factor_pos (d : Dim) : 0 < padFactor d := by
  have hs := strip_factor_pos d
  have ht : 0 < d.toNat := by cases d <;> decide
  unfold padFactor; positivity

lemma pad_prob (hr : 1 ≤ polaronR d U) :
    prob d 1 G.q (buffer d U) ≤ (21 * (d.toNat:ℝ)) / G.scale U 0 := by
  rw [G.scale_base,div_div_eq_mul_div,prob]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (buffer_le hr) (Nat.cast_nonneg (α := ℝ) d.toNat)]

lemma strip_mean (hr : 1 ≤ polaronR d U) (hz : 10 ≤ G.scale U 0)
    (s : G.Record) (f : Ensemble d L) :
    G.draws.mean (fun t => stripFactor d * stripCount U (G.lowSide s t) f) ≤
      padFactor d / G.scale U 0 * f.defects G.q (G.sparse s) := by
  have hh := mean_zone G.grid.positive G.grid.divides G.draws_product (G.union_inside s .void 10)
    (buffer_fits hr (by rwa [← G.scale_base])) (count f) (count_nonneg f)
  rw [surface_count G.grid.divides] at hh
  rw [Law.mean_scale,padFactor,mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (G.pad_prob hr)
    (defects_nonneg f _ _))) (strip_factor_pos d).le

def padPrice (d : Dim) := padFactor d * collarFactor d 14 * (rhoStarConst d / 6)

lemma pad_price_pos (d : Dim) : 0 < padPrice d := by
  have := pad_factor_pos d
  have := Sec1.rhoStarConst_pos d
  unfold padPrice collarFactor; positivity

lemma strip_payment (hu : 0 < U) (hb : 0 < b) (hr : 1 ≤ polaronR d U)
    (hz : 10 ≤ G.scale U 0) (hu' : 256 * (1+padFactor d) ≤ U)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (hM : 15 ≤ G.M) :
    G.draws.mean (fun t => stripFactor d * stripCount U (G.lowSide s t) (Pure (d := d) ψ hn)) ≤
      padPrice d * b * G.scale U 0 ^ (d.toNat-1) * G.payment U s ψ +
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 := by
  have hp := G.positive_scale hu 0
  have hf := pad_factor_pos d
  have he := (G.strip_mean hr hz s (Pure (d := d) ψ hn)).trans
    (mul_le_mul_of_nonneg_left (G.surface_defects hu hb hs ho hn hM)
      (div_pos hf hp).le)
  have hd := sparse_D_price (by positivity : 0 ≤ 1/G.scale U 0)
    (by linarith only [hz]) hf hr hu'
  have heq : padFactor d / G.scale U 0 * lowFee d b (G.scale U 0) =
      padPrice d * b * G.scale U 0 ^ (d.toNat-1) := by
    have hpow : G.scale U 0 ^ d.toNat = G.scale U 0 ^ (d.toNat-1) * G.scale U 0 := by
      rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    rw [lowFee,hpow,lower,padPrice]
    field_simp
  rw [pure_D U _ hn,← heq]
  linarith only [he,mul_le_mul_of_nonneg_right hd (D_pos (Pure (d := d) ψ hn) (G.nearSites s))]

end ExactHubbard.Layout
