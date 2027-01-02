-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Interaction d} {U b : ℝ}

lemma grand_shift (Z : Interaction d) (U a₀ μ r : ℝ) (κ : V d L → ℝ) (ψ : Vec d L) :
    grand Z U (a₀+r) μ Finset.univ κ ψ =
      grand Z U a₀ μ Finset.univ κ ψ + r * volume d U L * ‖ψ‖^2 := by
  have heq : regionVol (d := d) U (Finset.univ : SetOfSites d L) = volume d U L := by
    simp [regionVol,volume,torusSites,V,Site]
  unfold grand
  rw [heq]
  ring

namespace Layout
variable (G : Layout d L)

lemma localized_support (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) :
    G.onLeaf U b c₅ s (G.localized U b c₅ s ψ) := by
  intro X hx
  change (G.amplitude U b c₅ s X : ℂ) * ψ X = 0
  rw [hx, Complex.ofReal_zero, zero_mul]

lemma mean_tilt {U b c₅ α A C : ℝ} {s : G.Record} {f : Vec d L}
    (hf : G.onLeaf U b c₅ s f)
    (he : ∀ X, G.amplitude U b c₅ s X ≠ 0 →
      C ≤ α * G.pay U s X (G.centers 0) + A) :
    C * ‖f‖^2 ≤ α * G.payment U s f + A * ‖f‖^2 := by
  rw [payment, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : G.amplitude U b c₅ s X = 0
  · simp [hf X hx]
  · linarith only [mul_le_mul_of_nonneg_right (he X hx) (sq_nonneg ‖f X‖)]

/-- Shift the constant part of the chain energy to pay the bulk error
of each leaf with its actual squared weight. This avoids division by
the norm of a possibly vanishing component. -/
theorem aggregate (H : Contacts Z U b) {ε c c₅ a δ : ℝ}
    (hl : G.LeafBound H ε c c₅ δ)
    (hc : G.Chain Z U (H.a₀ + (H.p+δ+a)) H.m ε b
      (c * b ^ ((d.toReal-1)/d.toReal) / 4) c₅ a) :
    G.AllBound H c c₅ a δ := by
  obtain ⟨κ,hκ,ht,hs⟩ := hc
  intro ψ hn
  let t := interface d b (G.scale U 0) c
  let α := c * b ^ ((d.toReal-1)/d.toReal) / 4 * G.scale U 0 ^ (d.toNat-1)
  have hα : t = 4*α := by unfold t interface α; ring
  have bound (s : G.Record) (h : s ∈ G.leaves) :
      let f := G.localized U b c₅ s ψ
      H.slopeCost * (G.lowVolume U s * ‖f‖^2) + t/2 * G.payment U s f ≤
        grand Z U (H.a₀+(H.p+δ+a)) H.m Finset.univ (κ s) f - α * G.payment U s f := by
    let f := G.localized U b c₅ s ψ
    have hf := G.localized_support U b c₅ s ψ
    have hleaf := hl s h (κ s) (hκ s h) f hf
    have hcost := G.mean_tilt hf (ht s h)
    dsimp only
    rw [grand_shift]
    change (-H.p * volume d U L + H.slopeCost * G.lowVolume U s -
      cost (d := d) U ε (κ s) Finset.univ - δ * volume d U L) * ‖f‖^2 +
      t * G.payment U s f ≤ grand Z U H.a₀ H.m Finset.univ (κ s) f at hleaf
    rw [hα] at hleaf ⊢
    dsimp only [f,α] at hleaf ⊢
    linarith only [hleaf,hcost]
  have hsum := Finset.sum_le_sum bound

  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hchain := hs ψ
  rw [grand_shift, hn, one_pow, mul_one, mul_one] at hchain
  unfold expectedLow expectedPay
  refine hsum.trans ?_
  linarith only [hchain]

end Layout

/-- The constants and the depth-independent thresholds are chosen in the
order needed for the thermodynamic limit at each fixed depth. -/
theorem all_of_chain_leaf (hc : ExactHubbard.ChainLaw d) (hl : ExactHubbard.LeafLaw d) :
    AllLaw d := by
  intro C₀ hC
  obtain ⟨bc,hbc,chain⟩ := hc C₀ hC
  obtain ⟨bl,c,hbl,hc',leaf⟩ := hl C₀ hC
  refine ⟨min bc bl,c,lt_min hbc hbl,hc',?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := chain b ⟨hb.1,hb.2.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,ρ,hρ,hS⟩ := leaf b ⟨hb.1,hb.2.trans (min_le_right _ _)⟩
  let c₄ := c * b ^ ((d.toReal-1)/d.toReal) / 4
  have hb' := hb.1
  have h₄ : 0 < c₄ := by unfold c₄; positivity
  obtain ⟨c',hc'',hcS⟩ := ha M hM c₄ h₄
  let c₅ := min c' 1
  have h₅ : 0 < c₅ := lt_min hc'' zero_lt_one
  refine ⟨M,hM,c₅,⟨h₅,min_le_right _ _⟩,ρ,hρ,a c₅,?_⟩
  filter_upwards [hcS c₅ ⟨h₅,min_le_left _ _⟩, hS c₅ ⟨h₅,min_le_right _ _⟩] with S hA hB
  obtain ⟨e,he,hU⟩ := hB
  refine ⟨hA.1,min e 1,lt_min he zero_lt_one,?_⟩
  filter_upwards [hA.2,hU] with U hC' hL'
  intro ε hε Z hZ H k δ hd
  filter_upwards [hZ.2.2,hL' ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ Z hZ H k δ hd]
    with L hbnd hleaf
  intro inst heven G hg
  have hch := hC' ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ Z L heven.2
    (hbnd heven) G hg.1 hg.2.2.1 hg.2.2.2.1
  rw [hg.2.1] at hch
  exact G.aggregate H (hleaf heven G hg) (hch _ _)

theorem proposition_9_1_of_chain_leaf (hc : proposition_5_3) (hl : proposition_8_1) :
    proposition_9_1 := fun d => all_of_chain_leaf (hc d) (hl d)

end ExactHubbard
