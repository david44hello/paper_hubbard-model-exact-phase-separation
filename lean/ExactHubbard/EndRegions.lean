-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TorusRead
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

open Join Restore WeakExchange.CellSurface
variable {d : Dim} {L p l q : ℕ} [NeZero L] {Z : Interaction d}
    {a₀ m ε C₀ B U r ξ : ℝ} {O : Region d L}

lemma snap_empty (p l : ℕ) (v : V d L) (P : PartDraw d L p l) :
    snappedBoundary p l ∅ v P = ∅ := by
  simp [snappedBoundary,snapRegion,shiftRegion]

lemma endpoint_mean (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (h : O = ∅ ∨ O = Finset.univ) (F : Region d L → ℝ) :
    (Exterior.law hq p l O).mean F = F O := by
  have he (v : V d L) (P : PartDraw d L p l) : snappedBoundary p l O v P = O := by
    rcases h with rfl|rfl
    · exact snap_empty p l v P
    rw [← compl_compl (snappedBoundary p l Finset.univ v P),compl_snappedBoundary hp hl,
      Finset.compl_univ,snap_empty,Finset.compl_empty]
  rw [Exterior.law,section8Law,Law.mean_map]
  simp only [he,Law.mean_const]

/-- At either endpoint there is no interface cost, for any state and
any nonnegative reference tolerance in either dimension. -/
theorem endpoint_join (hA : AllowedAt Z L U C₀ B ε m) (hp : CellParams L p l)
    (hl : 2*l ≤ L) (hq : 2 ≤ q) (h : O = ∅ ∨ O = Finset.univ)
    (hmin : Lowest Z U a₀ m L r) (hξ : 0 ≤ ξ)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (f : Ensemble d L) (C : ℝ) :
    let π := Exterior.law hq p l O
    surfaceCubes d q O = ∅ ∧
    -r * π.mean (vol d (polaronR d U)) - ξ * volume d U L ≤
      π.mean (denseRhs f Z U a₀ m ε C κ) := by
  intro π
  have hi : edgeLayer (d := d) O = ∅ := by
    rcases h with rfl|rfl <;> simp [edgeLayer]
  have he : surfaceCubes d q O = ∅ := by
    rcases h with rfl|rfl <;> simp [surfaceCubes,WeakExchange.thicken,rim,boundary]
  refine ⟨he,?_⟩
  unfold π
  rw [endpoint_mean hp hl hq h,endpoint_mean hp hl hq h,denseRhs,hi]
  have hv : 0 ≤ volume d U L :=
    div_nonneg (torusSites_pos_real d).le (pow_nonneg (polaronR_pos d hA.pos).le _)
  have hd : localDoublons (d := d) (L := L) ∅ = 0 := by simp [localDoublons]
  rw [hd,avg_zero,mul_zero,add_zero]
  apply (sub_le_self _ (mul_nonneg hξ hv)).trans
  rcases h with rfl|rfl
  · simp [vol,empty_energy hA.interaction,cost]
  rw [GlueAverage.vol_univ]
  exact sub_le_iff_le_add.mp (Remove.few_mixed d hA.positive (by linarith only [hA.large])
    hA.cost hA.small hA.interaction hA.slope.1 hmin κ hk f)

end ExactHubbard.Coherent
