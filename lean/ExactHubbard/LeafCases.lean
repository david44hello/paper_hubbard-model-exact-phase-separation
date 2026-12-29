-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CollarTilt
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
variable {L : ℕ} [NeZero L] {U b c₅ ε c δ C₀ S ζ : ℝ}
    {Z : Interaction d} {H : Contacts Z U b}
variable (G : Layout d L)

lemma payment_scale (s : G.Record) (U : ℝ) (r : ℝ) (ψ : Vec d L) :
    G.payment U s ((r:ℂ) • ψ) = r^2 * G.payment U s ψ := by
  simp only [payment,Finset.mul_sum,PiLp.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]

lemma leaf_of_unit
    (h : ∀ s ∈ G.leaves, ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) 1) →
      ∀ ψ : Vec d L, G.onLeaf U b c₅ s ψ → ‖ψ‖ = 1 →
      -H.p * volume d U L + H.slopeCost * G.lowVolume U s -
        cost (d := d) U ε κ Finset.univ - δ * volume d U L +
        interface d b (G.scale U 0) c * G.payment U s ψ ≤
        grand Z U H.a₀ H.m Finset.univ κ ψ) :
    G.LeafBound H ε c c₅ δ := by
  intro s hs κ hk ψ hψ
  by_cases hz : ψ = 0
  · simp [hz,payment,grand,expect]
  have hp := norm_pos_iff.mpr hz
  let r : ℝ := ‖ψ‖⁻¹
  have h₁ : ‖(r:ℂ) • ψ‖ = 1 := by simp [r,norm_smul,Complex.norm_real,hp.ne']
  have h₂ : G.onLeaf U b c₅ s ((r:ℂ) • ψ) := fun X he => by
    rw [PiLp.smul_apply,hψ X he,smul_zero]
  have ht := h s hs κ hk _ h₂ h₁
  rw [G.payment_scale,Remove.grand_smul] at ht
  unfold r at ht
  rw [inv_pow] at ht
  field_simp at ht
  linarith only [ht]

/-- Unresolved comparison for records containing an interface. The
nearby doublons have already been assigned a separate energy reserve. -/
def MixedComparison (H : Contacts Z U b) (ε c c₅ δ : ℝ) :=
  ∀ s ∈ G.leaves, ¬ G.Solid s →
  ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
  ∀ ψ : Vec d L, G.onLeaf U b c₅ s ψ → ‖ψ‖ = 1 →
    -H.p * volume d U L + H.slopeCost * G.lowVolume U s -
      cost (d := d) U ε κ Finset.univ - δ * volume d U L +
      2 * interface d b (G.scale U 0) c * G.payment U s ψ ≤
      grand Z U H.a₀ H.m Finset.univ κ ψ + nearDoublons (d := d) U (G.nearSites s) ψ / 16

theorem leaf_cases (h : Regime Z U ε b C₀ ζ H)
    (hhi : PriceFloor Z U ε H.a₀ H.m H.p δ L)
    (hlo : PriceFloor Z U ε H.a₀ H.m' (H.m'*lower d b-H.E (lower d b)) δ L)
    (hM : 1 ≤ G.M) (hs : G.scale U 0 ≤ S+1) (hs' : 1 ≤ G.scale U 0)
    (hsm : exchangeJ U ^ 2 * (collarFactor d G.M * (S+1)^d.toNat) ≤
      c * b ^ ((d.toReal-1)/d.toReal))
    (hm : G.MixedComparison H ε c c₅ δ) : G.LeafBound H ε c c₅ δ := by
  apply G.leaf_of_unit
  intro s hleaf κ hk ψ hψ hn
  by_cases hsol : G.Solid s
  · exact G.solid_energy h hhi hlo hleaf hsol κ hk hn hψ c
  have hu : 0 < U := by linarith only [h.large]
  have h₁ := hm s hleaf hsol _ (raise_mem (by linarith only [h.large] : 8 ≤ U)
    (G.nearSites s) hk) ψ hψ hn
  have h₂ := G.price_of_raise hu h.small hM hs hs' hsm s κ hn
  have h₃ : 0 ≤ nearDoublons (d := d) U (G.nearSites s) ψ := by
    rw [nearDoublons,localDoublons,Spin.expect_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _)
  rw [split_near Z _ _ _ (G.nearSites s)]
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Layout
