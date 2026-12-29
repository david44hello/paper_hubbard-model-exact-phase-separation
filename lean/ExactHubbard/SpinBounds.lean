-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RealizedEmpty
public import ExactHubbard.LocalLoss
public import ExactHubbard.RowLoss
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore Absorb Coherent CellSurface FixedU.Marginal
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (weightedKinetic weightedOccupation)
variable {L n p r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
    {C C₀ b w ς ζ τ η C₂ U ε x : ℝ} {Z : Interaction .d3} {H : Contacts Z U b}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}
open Outside (enlargedCorners lossRegion)
variable {l : ℕ} {μ δ c₅ : ℝ} {W : Window} {T : SpinTable .d3 L}
  {D : Cells .d3 L (polaronR .d3 U) w} {a : V .d3 L} {P : Recorded .d3 L n}
variable {F : Heat.Family (Fin n) .d3 L} {Y : Region .d3 L} {R : ℝ}
open Outside (lossCoeff)
open FixedU.Marginal

def TraceBounds {ι : Type} [Fintype ι] (s : G.Record) (t : Draw .d3 G.q) (T : SpinTable .d3 L)
    (K : Cells .d3 L R w) (F : Heat.Family ι .d3 L) (C₂ η δ₁ δ₂ : ℝ)
    (β : Sites .d3 L → ℝ) : Prop :=
  let Z := (G.lowSide s t)ᶜ
  ∀ a ∈ corners .d3 L G.q, G.closeToEdge s .void 1 a →
    Heat.fiveEnergy .d3 R G.q F a ≤ C₂*((G.q:ℝ)/R)^3 →
    T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Z) G.grid R a) ≤ δ₁ ∧
    β a ≤ T.avg (fun e => K.badCharge η (e.cut Z) (enlarged .d3 L G.q a)) + δ₂

lemma row_bounds (hR : 0 < R) (hw : 0 < w) (hwr : 1 ≤ w*R) (hη : 0 < η)
    {D : Cells .d3 L R w} {δ₁ δ₂ : ℝ}
    (ha : a ∈ corners .d3 L G.q)
    (hy : lossRegion .d3 L G.q R w a ⊆ Y)
    (hc : T.avg (fun e => e.loss Y (lossRegion .d3 L G.q R w a)) ≤
      rhoStarConst .d3 * ((G.q:ℝ)/R)^3 * δ₁)
    (hb : Exterior.factor w η * T.avg (fun e => e.loss Y (lossRegion .d3 L G.q R w a)) ≤ δ₂) :
    T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Y) G.grid R a) ≤ δ₁ ∧
    T.avg (fun e => e.bad D η (enlarged .d3 L G.q a)) ≤
      T.avg (fun e => D.badCharge η (e.cut Y) (enlarged .d3 L G.q a)) + δ₂ := by
  constructor
  · have hh := T.ν.mean_le fun i _ => ((T.row i).count_loss G.grid hR hw ha Y).2
    rw [Law.mean_scale] at hh
    have hq := G.grid.positive
    exact le_of_mul_le_mul_left (hh.trans hc)
      (mul_pos (Sec1.rhoStarConst_pos .d3) (pow_pos (show 0 < (G.q:ℝ)/R by positivity) 3))
  have hh := T.ν.mean_le fun i _ => (T.row i).bad_loss hR hw hwr hη D
    (enlarged .d3 L G.q a) Y hy
  rw [Law.mean_add,Law.mean_scale] at hh
  exact hh.trans (add_le_add le_rfl hb)

theorem spin_bounds :
    ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 1 ≤ R₀ ∧
      ∀ {L p l N : ℕ} [NeZero L] [NeZero N] (G : Layout .d3 L)
        {s : G.Record} (t : Draw .d3 G.q) (hp : CellParams L p l)
        {τ R w C₂ μ δ η δ₁ δ₂ : ℝ} {ι : Type} [Fintype ι] (F : Heat.Family ι .d3 L),
        2 ≤ N → 1 ≤ l → 20*(2*l+2) ≤ L → ∀ (hτ : 0 < τ), R₀ ≤ R → 1 ≤ (G.q:ℝ)/R →
        21*w*R + (loopLen 3 (2*l):ℝ) ≤ G.q → nsq F = 1 → 1 ≤ w → 0 < η →
        lossCoeff .d3 C C₀ C₂ R τ l N ≤ rhoStarConst .d3 * δ₁ →
        Exterior.factor w η * (lossCoeff .d3 C C₀ C₂ R τ l N * ((G.q:ℝ)/R)^3) ≤ δ₂ →
        ∀ {W : Window} {D : Cells .d3 L R w} {T : SpinTable .d3 L},
        T.Realizes G hp hτ (G.lowSide s t)ᶜ F D W μ δ η →
        G.TraceBounds s t T D F C₂ η δ₁ δ₂
          (recordBeta (validCellParams_iff_cellParams.mpr hp) hτ G.q D η F) := by
  obtain ⟨C,C₀,R₀,hC,hC₀,hR₀,h⟩ := local_loss
  refine ⟨C,C₀,R₀,hC,hC₀,hR₀,?_⟩
  intro L p l N _ _ G s t hp τ R w C₂ μ δ η δ₁ δ₂ ι inst F hN hl hL hτ hR hs hscale hn hw hη
    h₁ h₂ W D T hT
  have hr := zero_lt_one.trans_le (hR₀.trans hR)
  have hw' := zero_lt_one.trans_le hw
  have hf : 0 ≤ Exterior.factor w η :=
    mul_nonneg (by positivity) (zero_le_one.trans (Outside.one_le_cellBadConst .d3 hw'.le (by positivity)))
  unfold TraceBounds
  intro Z a ha hc hk
  have hY : lossRegion .d3 L G.q R w a ⊆ Z := by
    refine Finset.Subset.trans (Outside.thicken_subset_five G.grid ha ?_) (five_away G ha hc t)
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hscale
  have hh := (hT.loss _).trans_le (h G t hp F hN hl hL hτ hR hs hscale hn ha hc hk)
  rw [← hT.bad]
  refine G.row_bounds hr hw' (one_le_mul_of_one_le_of_one_le hw (hR₀.trans hR)) hη ha hY
    (hh.trans ?_) ((mul_le_mul_of_nonneg_left hh hf).trans h₂)
  rw [mul_right_comm _ _ δ₁]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end ExactHubbard.Layout
