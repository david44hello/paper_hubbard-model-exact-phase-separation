-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RadiusPrice
public import WeakExchange.TruncatedPair
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb
variable {L : ℕ} [NeZero L] (G : Layout d L) {ψ : Vec d L}
    {U K γ τ : ℝ}

abbrev boundarySet (s : G.Record) (r : ℕ) := collarBoundary d G.q (G.dense s r)
abbrev eligible (s : G.Record) := WeakExchange.collar d L G.q G.M (G.phase s .full)
def earns (s : G.Record) (r : ℕ) :=
  (G.eligible s).filter (withinDist d L G.q (G.phase s .full) (r-9))

def outerTail (d : Dim) (M : ℕ) (K : ℝ) :=
  147456 * (2:ℝ)^19 * K * ((2:ℝ)*M+1)^d.toNat * (1/2:ℝ)^M

lemma grid_factor_pos (d : Dim) : 0 < gridFactor d := by
  unfold gridFactor collarFactor; positivity

lemma exchange_width (hu : 0 < U) :
    WeakExchange.width d (exchangeJ U) G.q = G.scale U 0 := by
  rw [G.scale_base]
  exact (Low.cubeSide_eq_width d hu.ne' G.q).symm

lemma radius_count (s : G.Record) (U : ℝ) (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1) :
    (radiusLaw G.M hM).mean (fun r => ((G.boundarySet s r.1).card:ℝ)) ≤
      61450 * gridFactor d * G.payment U s ψ := by
  have h := mean_collarBoundary_mul_nsq_le G.grid (by norm_num : (0:ℝ) < 1)
    (G.phase s .full) (marker d L) hM
  simp only [marker_unit,mul_one] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (G.marker_payment s U 1 hn) (by norm_num))

lemma radius_charge (s : G.Record) (hu : 0 < U) (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (hz : 147456*K ≤ γ * G.scale U 0)
    (g : V d L → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcap : ∀ x ∈ G.eligible s, g x ≤ 2 * G.scale U 0 ^ d.toNat) :
    let π := radiusLaw G.M hM
    let z := G.scale U 0
    π.mean (fun r => K/z * ∑ x ∈ G.boundarySet s r.1, g x) ≤
      π.mean (fun r => γ * ∑ x ∈ G.earns s r.1, g x) +
        outerTail d G.M K * (z^(d.toNat-1) * (gridFactor d * G.payment U s ψ)) := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have h := mean_collarBoundary_charge_absorb G.grid hj hk hc (G.phase s .full)
    (marker d L) hM g hg (by rw [G.exchange_width hu,marker_unit,mul_one]; exact hcap)
    (by rwa [G.exchange_width hu])
  dsimp only at h
  rw [G.exchange_width hu] at h
  have hz' := G.positive_scale hu 0
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (G.marker_payment s U (exchangeJ U) hn)
      (pow_pos hz' _).le) (by positivity)) _)

lemma compare_draw {ι : Type} [Fintype ι] (π : Law ι) (a b : ι → ℝ) {e : ℝ}
    (h : π.mean a ≤ π.mean b + e) :
    ∃ i, 0 < π.weight i ∧ a i ≤ b i + e := by
  obtain ⟨i,hi,hv⟩ := TruncatedPair.Law.exists_le_mean π (fun j => a j - b j)
  simp only [Law.mean,mul_sub,Finset.sum_sub_distrib] at h hv
  exact ⟨i,hi,by linarith only [h,hv]⟩

end ExactHubbard.Layout
