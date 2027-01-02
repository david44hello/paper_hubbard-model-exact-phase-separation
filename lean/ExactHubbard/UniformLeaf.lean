-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PriceFloor
public import ExactHubbard.SolidLeaf
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Leaf
variable {L : ℕ} [NeZero L] {U ε C₀ ζ b c₅ δ : ℝ} {Z : Interaction d} {H : Contacts Z U b}
variable (G : Layout d L) {s : G.Record}

/-- A terminal record with zero price on some configuration has a
single kind, even where individual base cubes were never measured. -/
def Solid (s : G.Record) :=
  (∀ x ∈ G.centers 0, G.kind s x = .full) ∨ (∀ x ∈ G.centers 0, G.kind s x = .void)

lemma non_solid_pay (U : ℝ) (h : ¬ G.Solid s) (X : Occupation d L) :
    1 ≤ G.pay U s X (G.centers 0) := by
  by_contra! hlt
  exact h (G.pure_of_zero (G.amount_zero hlt))

lemma solid_energy (h : Regime Z U ε b C₀ ζ H)
    (hhi : PriceFloor Z U ε H.a₀ H.m H.p δ L)
    (hlo : PriceFloor Z U ε H.a₀ H.m' (H.m'*lower d b-H.E (lower d b)) δ L)
    (hs : s ∈ G.leaves) (hsol : G.Solid s)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) 1)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) (hf : G.onLeaf U b c₅ s ψ) (c : ℝ) :
    -H.p * volume d U L + H.slopeCost * G.lowVolume U s -
      cost (d := d) U ε κ Finset.univ - δ * volume d U L +
      interface d b (G.scale U 0) c * G.payment U s ψ ≤
        grand Z U H.a₀ H.m Finset.univ κ ψ := by
  have hzero : G.payment U s ψ = 0 := by
    simp only [payment,fun X => G.zero_of_pure U X hsol,mul_zero,Finset.sum_const_zero]
  rw [hzero,mul_zero,add_zero]
  have hk' (x) : κ x ∈ Set.Icc (0:ℝ) (U/4) :=
    ⟨(hk x).1,(hk x).2.trans (by linarith only [h.large])⟩
  rcases hsol with hfull | hlow
  · have hz : (G.centers 0).filter (fun x => G.kind s x = .void) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hx
        rw [hfull x hm] at he; contradiction
    rw [lowVolume,hz,Finset.card_empty,Nat.cast_zero,mul_zero,mul_zero,add_zero]
    exact hhi κ hk' ψ hn
  have hv : G.lowVolume U s = volume d U L := by
    rw [lowVolume,Finset.filter_eq_self.mpr hlow,mul_comm,G.base_volume]
  have hu : 0 < U := by linarith only [h.large]
  have hc := G.low_solid_charge hu ⟨h.density.1,h.density.2.trans (by norm_num)⟩ hs hlow hf hn
  have hi := H.right.2 _ H.left.1
  have hgap := sub_nonneg.mpr (Contacts.ordered (H := H) h.density)
  have hρ : 0 < lower d b := mul_pos h.density.1 (Sec1.rhoStarConst_pos d)
  have hp : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hu) _)
  have hbase := hlo κ hk' ψ hn
  rw [hv,Contacts.slopeCost,Contacts.p]
  unfold grand at hbase ⊢
  linarith only [hbase,mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hc hgap,mul_nonneg hgap (mul_pos hρ hp).le]

end ExactHubbard.Layout
