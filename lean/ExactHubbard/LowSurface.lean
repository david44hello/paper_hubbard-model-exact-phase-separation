-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemainderCharge
public import ExactHubbard.LowDefects
public import ExactHubbard.ContourPayment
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
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {ψ : Vec d L} {U b c₅ : ℝ}

abbrev sparse (s : G.Record) := G.inside s .void 10

lemma surface_defects (hu : 0 < U) (hb : 0 < b) (hs : s ∈ G.leaves)
    (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (hM : 15 ≤ G.M) :
    let f := Pure (d := d) ψ hn
    f.defects G.q (G.sparse s) ≤ lowFee d b (G.scale U 0) * G.payment U s ψ +
      2 * f.avg (localDoublons (G.nearSites s)) := by
  intro f
  rw [← surface_count G.grid.divides]
  exact G.low_defects hu hb hs ho hn hM fun _ hx =>
    G.surface_support s .void (by decide : 4 ≤ 10) hx

lemma inner_charge (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hs : s ∈ G.leaves)
    (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (hM : 15 ≤ G.M) :
    (∑ X, ‖ψ X‖^2 * ∑ a ∈ G.core s .void 12, G.cubeCharge X a) ≤
      lower d b / 3 * G.lowVolume U s := by
  have ht := G.centers_core s .void 12
  have hl (x) (hx : x ∈ G.core s .void 12) := G.core_kind (ht hx) (Finset.mem_filter.mp hx).2
  have hd (x) (hx : x ∈ G.centers 0) (hk : G.kind s x = .void) (ha : x ∉ G.collar s G.M) :
      x ∈ G.core s .void 12 := Finset.mem_filter.mpr ⟨by rwa [G.centers_zero] at hx,
        G.away_core hx hk (fun h => ha (G.collar_mono s (by omega) h))⟩
  calc
    _ ≤ ∑ X, ‖ψ X‖^2 * (lower d b / 3 * G.lowVolume U s) := by
      refine Finset.sum_le_sum fun X _ => ?_
      by_cases hz : ψ X = 0
      · simp [hz]
      have hf := G.leaf_fits hb.1 hs (show G.amplitude U b c₅ s X ≠ 0 from fun h => hz (ho X h))
      exact mul_le_mul_of_nonneg_left (G.low_blocks hu hb hs hf ht hl hd) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul]

theorem sparse_charge (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hs : s ∈ G.leaves)
    (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (hM : 15 ≤ G.M) (t : Draw d G.q) :
    let f := Pure (d := d) ψ hn
    f.avg (chargeOp (shift (d := d) (G.sparse s) t)) ≤
      lower d b / 3 * G.lowVolume U s +
        (lowFee d b (G.scale U 0) * G.payment U s ψ +
          2 * f.avg (localDoublons (G.nearSites s))) := by
  intro f
  apply (G.charge_with_remainder hn (G.centers_core s .void 12)
    (fun _ h => G.inner_zero t (r := 10) h)).trans
  refine add_le_add (G.inner_charge hu hb hs ho hn hM) (G.low_defects hu hb.1 hs ho hn hM ?_)
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  exact G.shift_remainder t (by decide : 2 ≤ 10) h₁ h₂

end ExactHubbard.Layout
