-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HighEnergy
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice
variable {C C₀ b w ς ζ τ η η' C₂ U ε x : ℝ} {L q m l : ℕ} [NeZero L]
    {Z : Interaction .d3}

def interfaceCost {n : ℕ} (C C₀ C₂ b w ς ζ η R : ℝ) (q : ℕ) (O : Region .d3 L)
    (K : Cells .d3 L R w) (hv : ValidCellParams L m l) (hτ : 0 < τ)
    (Y : TJConf (Sites .d3 L) → EuclideanSpace ℂ (Fin n)) :=
  let a := Cube.hotRate .d3 C₀
  let c := Cube.coldRate .d3
  let H := totalBadFactor .d3 w ς ζ 24
  firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
    (Cube.defectRate a c H ς w η) O (recordEmpty hv hτ q K η Y)
    (fun z => recordBeta hv hτ q K η Y z + Cube.surplus R C₂ q Y z) +
    (1/w + stripRate ς C / w + areaCharge .d3 w b) * area q R O

def PhysicalComparison (H : Contacts Z U b) (C C₀ C₂ ε w ς ζ η x : ℝ)
    (hτ : 0 < τ) (hq : 2 ≤ q) (L : ℕ) [NeZero L] : Prop :=
  let R := polaronR .d3 U
  let l := Exterior.side R
  ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ},
    IsLocalGauge (torusGraph 3 L) g → (∀ t, Spin.shiftSigns (d := .d3) t (u t)) →
    ∀ (v : V .d3 L → ℝ), (∀ y, v y ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ {m n : ℕ} (hp : CellParams L m l) (K : Cells .d3 L R w)
      (_G : WeakExchange.Grid .d3 L q), K.k ∣ q → K.offset = 0 →
    ∀ (S : Region .d3 L), S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq m l O
    let hv := validCellParams_iff_cellParams.mpr hp
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {f : Ensemble .d3 L} {ψ : Recorded .d3 L n}, f.RecordedBy ψ →
    -H.p * ρ.mean (vol .d3 R) - x * volume .d3 U L ≤
      ρ.mean (denseRhs f Z U H.a₀ H.m ε (272*Dim.d3.toNat) v) +
      interfaceCost C C₀ C₂ b w ς ζ η R q O K hv hτ (amplitudes g (numbered ψ).ψ)

lemma adjust_comparison {a v p p' ξ E T c A : ℝ}
    (ha : 0 ≤ a) (hv : a ≤ v) (hc : c ≤ 1/w) (hA : 0 ≤ A)
    (hd : 0 ≤ ξ) (hξ : ξ ≤ x/2) (hp : |p'-p| ≤ ξ)
    (h : -p'*a - ξ*v ≤ E + T + c*A) :
    -p*a - x*v ≤ E + (T + 1/w*A) := by
  linarith only [h,mul_le_mul_of_nonneg_right (abs_le.mp hp).2 ha,
    mul_le_mul_of_nonneg_left hv hd,mul_le_mul_of_nonneg_right hc hA,
    mul_le_mul_of_nonneg_right hξ (ha.trans hv)]

def shellLimit (d : Dim) (w : ℝ) := 1 / (2 * shellCoeff d * w^2)

lemma wall_fee (d : Dim) {R : ℝ} (hw : 0 < w) (hR : 0 < R)
    (hbig : 2 * walls d C₀ * w ≤ R) :
    walls d C₀ / R + shellLimit d w * shellCoeff d * w ≤ 1/w := by
  have h₁ : walls d C₀ / R ≤ 1/(2*w) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith only [hbig]
  have h₂ : shellLimit d w * shellCoeff d * w = 1/(2*w) := by
    have hs := shellCoeff_pos d
    unfold shellLimit
    field_simp
  linarith only [h₁,h₂,show 1/(2*w) + 1/(2*w) = 1/w by ring]

end ExactHubbard.Coherent
