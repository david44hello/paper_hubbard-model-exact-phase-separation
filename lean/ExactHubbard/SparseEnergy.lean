-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SparseVolume
public import ExactHubbard.SparseAlgebra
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
    {U b c₅ C C₀ ε ζ δ : ℝ} {ψ : Vec d L}
    {Z : Interaction d} {H : Contacts Z U b}

def net (H : Contacts Z U b) (ε : ℝ) (f : Ensemble d L) (κ : V d L → ℝ)
    (A : SetOfSites d L) :=
  f.energy Z U H.a₀ H.m A κ + H.p * regionVol (d := d) U A + cost (d := d) U ε κ A

abbrev lowSide (s : G.Record) := shift (d := d) (q := G.q) (G.sparse s)

lemma scale_base (U : ℝ) : G.scale U 0 = (G.q:ℝ)/polaronR d U := by
  rw [scale,sideAt,G.base,one_mul]

/-- Section 8, region A. Only the boundary expense proportional to b,
the finite-size tolerance and one part in 128 of the reserved energy remain. -/
theorem sparse_energy (h : Regime Z U ε b C₀ ζ H)
    (hc : 0 < C) (hcU : 256*(1+C) ≤ U) (he : ε + 1/polaronR d U ≤ b)
    (hz : 1 ≤ G.scale U 0) (hg : H.m-H.m' ≤ 1/G.scale U 0)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (hM : 15 ≤ G.M) (P : Law (Draw d G.q)) (κ : V d L → ℝ)
    (hl : LowLineBound H ε C δ G.q (G.sparse s) P κ (Pure (d := d) ψ hn)) :
    H.slopeCost * G.lowVolume U s ≤
      P.mean (fun t => net H ε (Pure (d := d) ψ hn) κ (G.lowSide s t)) +
      sparseFactor d C * b * G.scale U 0 ^ (d.toNat-1) * G.payment U s ψ +
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 + δ * volume d U L := by
  let f := Pure (d := d) ψ hn
  have hb : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨h.density.1,by linarith only [h.density.2]⟩
  have hu : 0 < U := by linarith only [h.large]
  have hr := polaronR_pos d hu
  have hp := G.positive_scale hu 0
  have hρ : 0 < lower d b := mul_pos hb.1 (Sec1.rhoStarConst_pos d)
  have hv : 0 ≤ G.lowVolume U s := by unfold lowVolume; positivity
  have hε := h.small.1
  have hq : P.mean (fun t => f.avg (chargeOp (G.lowSide s t))) ≤
      lower d b / 3 * G.lowVolume U s + (lowFee d b (G.scale U 0) * G.payment U s ψ +
        2 * f.avg (localDoublons (G.nearSites s))) := by
    rw [← P.mean_const (lower d b / 3 * _ + _)]
    exact P.mean_le fun t _ => G.sparse_charge hu hb hs ho hn hM t
  unfold LowLineBound at hl
  dsimp only at hl
  rw [← G.scale_base] at hl
  have h₁ := sparse_algebra hρ hv (sub_nonneg.mpr (Contacts.ordered (H := H) h.density))
    hc hp (by positivity : 0 ≤ ε + 1 / polaronR d U + lower d b)
    (D_pos f (G.nearSites s)) (G.sparse_volume hu s hn P) hq
    (G.surface_defects hu hb.1 hs ho hn hM) (G.sparse_area U s hn) hl
    (pow_pos hp _).le (sparse_fee d hc hb.1 hp hg he)
    (sparse_D_price hg hz hc h.radius hcU) (G.payment_nn U s ψ)
  simp only [net,Law.mean_add,Law.mean_scale,Contacts.slopeCost,pure_D U _ hn]
  dsimp only [lowSide,f] at h₁ ⊢
  linarith only [h₁]

end ExactHubbard.Layout
