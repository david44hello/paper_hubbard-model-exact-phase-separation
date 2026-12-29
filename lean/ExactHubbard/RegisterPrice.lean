-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterMesh
public import ExactHubbard.RegisterWindow
public import ExactHubbard.FamilyMotion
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

open WeakExchange.Geometry ReadingMatch JointState
open Outside (unifSiteLaw untruncBadCharge)
variable {m : ℕ} {τ R w : ℝ}

def familyAt [Mesh] (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Y : Region .d3 L) (v : Sites .d3 L) :=
  ∑ s : Outcome .d3 L l τ v,
    let φ := mixRead l τ Finset.univ v s f
    let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
    ∫ ω, mixWeight l v φ ω * untruncBadCharge K (2*η) Ω (mixPair l v φ ω) Y
      ∂allMeasure (Sites .d3 L) (Sites .d3 L)

theorem familyAt_eq (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample Dim.d3.toNat L m l) (K : Cells .d3 L R w) (η : ℝ)
    (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι) (Y : Region .d3 L) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := .d3) hp ω).setup hτ (coordAmp f)
    familyAt l K τ η (coord f) Y (jitterV hp ω) =
      ∫ σ, M.fullWeight σ * K.rawBadCharge (2*η) (M.fullPair σ) (M.fullOmega σ.1) Y
        ∂M.fullMeasure := by
  intro inst M
  let e := jitterOutcomeEquiv .d3 τ hp ω
  have hi := integrable_fullWeight_mul_rawBadCharge M K (2*η) Y
  unfold familyAt
  rw [← Equiv.sum_comp e, SpinMeasurementSetup.fullMeasure, integral_prod _ hi, integral_count]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh := mesh_read hp hτ ω f s
  dsimp only [e]
  rw [hh.1,hh.2]
  exact (mesh_spin hp hτ ω f s (fun p => untruncBadCharge K (2*η) (M.fullOmega s) p Y)).2

theorem mesh_beta (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells .d3 L R w) (η : ℝ) (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι)
    (z : Sites .d3 L) :
    Marginal.recordBeta hp hτ q K η f z =
      (∑ ω : PartSample Dim.d3.toNat L m l,
        let _ : Mesh := jitterMesh hp ω
        mixBad l K τ η (coord f) (enlarged .d3 L q z)) /
      (Fintype.card (PartSample Dim.d3.toNat L m l) : ℝ) := by
  let F : Mesh → Sites .d3 L → ℝ := fun inst =>
    let _ : Mesh := inst
    familyAt l K τ η (coord f) (enlarged .d3 L q z)
  unfold Marginal.recordBeta
  congr 1
  refine Eq.trans ?_ (jitter_unif_sum .d3 hp F)
  exact Finset.sum_congr rfl fun ω _ => (familyAt_eq hp hτ ω K η f _).symm

end ExactHubbard.Coherent
