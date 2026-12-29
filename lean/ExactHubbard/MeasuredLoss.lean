-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpinTable
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette Absorb
open Outside (unifSiteLaw)
open WeakExchange.Geometry Layout
variable {α : Type} [Fintype α] {q p : ℕ} {R w μ δ τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Outside (lossRegion lossCoeff thicken_subset_five)

theorem mixed_loss (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] {L l N : ℕ} [NeZero L] [NeZero N]
      {τ R r : ℝ}, 2 ≤ N → 1 ≤ l → 20*(2*l+2) ≤ L →
      0 < τ → 0 < R → (loopLen d.toNat (2*l):ℝ) ≤ r →
      ∀ (Z Y : Region d L), Y ⊆ Z → ∀ {ι : Type} [Fintype ι] (F : Heat.Family ι d L),
      mixedMean l τ (unifSiteLaw d L) Z (coord F) (observedLoss l τ Z (coord F) Y) ≤
        C/τ * ((l:ℝ)/R)^2 * (R^2 * kinetic d (thicken d r Y) F) +
          13/(τ*(N:ℝ)) * occupation d Y F := by
  obtain ⟨C,hC,h⟩ := Flex.local_outside_lowExchange_le d
  refine ⟨C,hC,?_⟩
  intro mesh L l N _ _ τ R r hN hl hL hτ hR hr Z Y hy ι inst F
  let π := unifSiteLaw d L
  unfold mixedMean
  refine le_trans (π.mean_le ?_) (π.mean_const _).le
  intro v _
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h L l N hN hl hL hτ hR hr v Z Y hy (coord F i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at he
  rw [← kinetic_register,← occupation_register]
  refine le_trans (le_of_eq ?_) he
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  let φ := mixRead l τ Z v s (coord F)
  let B := Y \ lowExchangeRegion d L l τ v Z s
  refine Eq.trans ?_ (integral_finsetSum Finset.univ
    (fun i _ => integrable_raw_localTrace (l := l) v (φ i) B))
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (mix_split l v φ ω).trace B)

set_option maxHeartbeats 600000 in
theorem five_occupancy (d : Dim) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L q : ℕ} [NeZero L] (_D : WeakExchange.Grid d L q), 3 ≤ L →
      ∀ {R : ℝ}, R₀ ≤ R → 1 ≤ (q:ℝ)/R →
      ∀ {a : Sites d L}, a ∈ corners d L q → ∀ {ι : Type} [Fintype ι] (F : Heat.Family ι d L),
        occupation d (Absorb.fiveCube d L q a) F ≤
          (5:ℝ)^d.toNat * (Heat.fiveEnergy d R q F a + C*((q:ℝ)/R)^d.toNat * nsq F) := by
  obtain ⟨C,R₀,hC,hR₀,hvol⟩ := Outside.five_volume d
  refine ⟨C,R₀,hC,hR₀,?_⟩
  intro L q _ D hL R hR hs a ha ι _ F
  have h (f : CWave d L) : occupation d (Absorb.fiveCube d L q a) f ≤
      (5:ℝ)^d.toNat * (R^2 * kinetic d (Absorb.fiveCube d L q a) f + C*((q:ℝ)/R)^d.toNat * nsq f) := by
    rw [FixedU.occupation_parts,FixedU.kinetic_parts,FixedU.mass_parts]
    have h₁ := hvol D hL hR hs ha (fun η => (f η).re)
    have h₂ := hvol D hL hR hs ha (fun η => (f η).im)
    unfold Absorb.cubeKinetic at h₁ h₂
    linarith only [h₁,h₂]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h (coord F i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_mass] at hh
  rw [Heat.fiveEnergy,← occupation_register,← kinetic_register]
  exact hh

end ExactHubbard.Coherent
