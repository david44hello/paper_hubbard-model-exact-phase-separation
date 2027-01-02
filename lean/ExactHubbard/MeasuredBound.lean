-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Realization
public import WeakExchange.JointMarginalCost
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

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Region d L}
    {τ R w ς : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : Gluing R w ς kc s r K H)
    {U a₀ μ p C₀ ε D : ℝ} {Z : Interaction d} {f f' : Ensemble d L}
    {col : V d L → Bool}
    {ζ η : ℝ} {l : ℕ} {u : Spinor}
    {g : TJConf (V d L) → ℝ}

open Whitney HubbardTexture

def sideMean (s : Side A τ P ι κ) (I J : Region d L) (C : Cells d L R w)
    (u : Spinor) (ς η m : ℝ) (kc l : ℕ) :=
  ∫ ω, s.cost I J R w ς m (freeRate d l) kc u (s.nonfull C η) (s.mNonfull C η) ω
    ∂readMeasure A τ P ι

def bondFee (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (A B : Region d L) :=
  (exchangeDensity d.toNat / (2*d.toReal) *
    ((boundary d L A).card + ((boundary d L B).card:ℝ))) / R^d.toNat

set_option maxHeartbeats 2200000 in
/-- Unmodified two-sided estimate for a fixed choice of both surfaces. -/
theorem measured_bound (h : AllowedAt Z L U C₀ D ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (k : V d L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    (hR : R = polaronR d U)
    (X : SpinScales d L R w ς ζ η kc) (C C' : Cells d L R w) (hu : sq2 u = 1)
    (hl₁ : 1 ≤ l) (hL : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (hm : 0 ≤ reducedSlope d U μ C₀) (hRL : R ≤ L) (hwR : 64 ≤ w*R) (hwL : w*R ≤ 32*L)
    (sep : JointState.Separated R w A B) :
    let m := reducedSlope d U μ C₀
    margin (d := d) U p C₀ ε k A B ≤
      f.energy Z U a₀ μ A k + chargeEdge U f A +
      (f'.energy Z U a₀ μ B 0 + chargeEdge U f' B) +
      (sideMean s A B C u ς η m kc l + sideMean r A B C' u ς η m kc l +
        bulkError R m A B + bondFee d R A B) := by
  intro m
  obtain ⟨col,hc⟩ := hbip
  obtain ⟨_,_,Ξ,_,_,hres,hi,hj,he⟩ :=
    X.marginal_comparison C C' s r hu hl₁ hL hb hb' hτ h₁ h₂ hm hRL hwR hwL sep
  let T := X.collar C C' s r hu (SpinScales.gap_of_separated s r sep)
  have hh := gluing_trial (T.glue m) h hl ha k hk hc (by omega) ()
    (realized (s := s) hc (one_mul 1) (by omega) hg hτ hf)
    (realized (s := r) hc (prefix_sq A) (by omega) hg hτ hf') hres
  apply hh.trans
  refine add_le_add_right ?_ _
  rw [increment,← hR,(real_of_complex hi).surfaceEnergy_eq _ _ (Finset.Subset.refl A),
    (real_of_complex hj).surfaceEnergy_eq _ _ (Finset.Subset.refl B)]
  unfold sideMean bondFee m
  unfold SpinScales.collar at he
  dsimp only at he
  linarith only [he]

end ExactHubbard.Coherent
