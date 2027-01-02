-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipTotal
public import ExactHubbard.ClipSites
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

def clipCost (d : Dim) (C₀ ε : ℝ) := clipRate d C₀ + 2 * (shortFactor d C₀ + ε)

lemma clipCost_nn (d : Dim) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ clipCost d C₀ ε := by
  unfold clipCost clipRate shortFactor
  positivity

set_option maxHeartbeats 1400000 in
theorem clip_energy {B : ℝ} (h : AllowedAt Z L U C₀ B ε μ)
    (hU : 300000 ≤ U) (hL : 4 ≤ L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (hb : Bipartite (torusGraph d.toNat L))
    (hf : Records g f F) (S A : Region d L) (k : V d L → ℝ) (hk : ∀ x, k x ≤ U/4) (a₀ : ℝ) :
    let R := polaronR d U
    let m := reducedSlope d U μ C₀
    let Q := removeHolesEuclidean (stdSign _) 0 (thetaS d R S A) F
    (clip R S A f).energy Z U a₀ μ A k - surfaceEnergy d R m A Q ≤
      f.energy Z U a₀ μ A k - surfaceEnergy d R m A F +
        clipCost d C₀ ε * regionVol (d := d) U (lostSites d R S A) := by
  intro R m Q
  let Y := clip R S A f
  obtain ⟨j,v,hv⟩ := Leaf.recorded_exists f
  obtain ⟨j',v',hv'⟩ := Leaf.recorded_exists Y
  have hQ : Records g Y Q := records_removed (by omega) hg hb hf (thetaS d R S A)
    (lostSites d R S A) (fun _ hx => thetaS_eq_zero_of_notMem_lostSites d R S A hx)
  have h₁ := clip_links (by linarith only [hU] : 4 ≤ U) h.radius h.size A S hv hv'
  have h₂ := clip_sites hU h.positive.le h.slope.1 a₀ A S f k hk
  have h₃ := change_terms h.interaction h.pos h.positive.le (thetaS d R S A) A (lostSites d R S A) f
  unfold R
  rw [records_surface hg hL h.pos hQ hv',records_surface hg hL h.pos hf hv,regional,regional]
  dsimp only [clipCost,Y,clip,m,R,add_mul] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Coherent
