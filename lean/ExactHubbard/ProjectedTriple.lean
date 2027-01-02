-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerLocal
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {α β γ δ η ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ]
    (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : Occupation d L → Fock α) (v : Occupation d L → Fock β)

omit [DecidableEq α] in
lemma cut_pair_zero (E : SetOfSites d L) {X : Occupation d L} {x : V d L}
    (hx : x ∈ A) (h₀ : (x,0) ∈ X) (h₁ : (x,1) ∈ X) :
    cutRow A E u X = 0 := by
  have he : entryFactor (d := d) A E X = 0 := by
    by_contra hn
    have h : x ∈ A ∩ FixedU.doublons (d := d) X :=
      Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀,h₁⟩⟩
    rw [no_inner_pair hn] at h
    exact Finset.notMem_empty _ h
  rw [cutRow,he,zero_smul]

def erasedWave (E R : SetOfSites d L) (t : Finset η × ξ) :=
  triple A B (raw B W w D (cutRow A E u) (cutRow B R v) t)

lemma erased_projected (E R : SetOfSites d L) (t : Finset η × ξ) :
    erasedWave W w D u v E R t ∈ projectedSpace (V d L) := by
  intro X hX
  unfold NoDouble at hX
  push Not at hX
  obtain ⟨x,h₀,h₁⟩ := hX
  rw [erasedWave,triple,sew,vacuum_cross,sew,vacuum_cross]
  let S := X ∩ Swap.sites (d := d) (A ∪ B)
  let T := X \ Swap.sites (d := d) (A ∪ B)
  have hp : raw B W w D (cutRow A E u) (cutRow B R v) t
      (S ∩ Swap.sites A) (S \ Swap.sites A) T = 0 := by
    by_cases ha : x ∈ A
    · have he : cutRow A E u (S ∩ Swap.sites A) = 0 := cut_pair_zero u E ha
        (by simp [S,Swap.sites_mem,ha,h₀]) (by simp [S,Swap.sites_mem,ha,h₁])
      simp [raw,he,Spins.fill_zero]
    by_cases hb : x ∈ B
    · have he : cutRow B R v (S \ Swap.sites A) = 0 := cut_pair_zero v R hb
        (by simp [S,Swap.sites_mem,hb,ha,h₀]) (by simp [S,Swap.sites_mem,hb,ha,h₁])
      simp [raw,he,Spins.fill_zero]
    have he : D.amp T = 0 := D.single T x (by simp [ha,hb])
      (by simp [T,Swap.sites_mem,ha,hb,h₀]) (by simp [T,Swap.sites_mem,ha,hb,h₁])
    simp [raw,Spins.fill,he]
  rw [hp,mul_zero,mul_zero]

theorem charge_free_surface {U : ℝ} (hL : 4 ≤ L) (hu : 0 < U) (h : Gap (d := d) A B)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (μ : ℝ) (t : Finset η × ξ) :
    let T := layerTest (d := d) U (exchangeDensity d.toNat) μ (A ∪ B)ᶜ
    let z := polaronR d U
    chargeFree A B T (raw B W w D u v t) ≤
      ∑ R ∈ B.powerset, ∑ E ∈ A.powerset,
        let F := LocalGauge.gauged g (erasedWave W w D u v E R t)
        surfaceEnergy d z μ Finset.univ F - surfaceEnergy d z μ A F - surfaceEnergy d z μ B F := by
  intro T z
  rw [charge_free_raw]
  exact Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun E _ =>
    layer_surface hL hu h (erased_projected W w D u v E R t) hg μ

end ExactHubbard.Coherent
