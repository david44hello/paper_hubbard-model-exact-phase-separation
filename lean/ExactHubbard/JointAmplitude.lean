-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JoinedGauge
public import ExactHubbard.ThreeChannel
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

open scoped ComplexOrder
open HubbardDoping.Spin HubbardTexture
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {P : SetOfSites d L}
    {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]
    (h : Disjoint A B) (ε : V d L → Bool)
    (u : ι → Occupation d L → Fock ↥Aᶜ) (v : κ → Occupation d L → Fock ↥Bᶜ)
    {T₁ : Matrix ↥(layer A B) ↥Aᶜ ℂ} (h₁ : (1-T₁*T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer A B) ↥Bᶜ ℂ} (h₂ : (1-T₂*T₂ᴴ).PosSemidef)
    {φ φ' ψ : V d L → ℝ}
    (hw : ∀ z ∈ layer A B, φ z ^ 2 + ψ z ^ 2 + φ' z ^ 2 ≤ 1)
    {γ : Matrix ↥(layer A B) ↥(layer A B) ℂ}
    (hγ : γ.PosSemidef) (hγ' : (1-γ).PosSemidef)
    (hP : P ⊆ layer A B) (h₀ : ∀ z ∈ P, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    (χ : Cfg ↥P → EuclideanSpace ℂ ξ) (z : V d L → Spinor)
    (i₀ : ξ) (hχ : (∑ σ, ‖χ σ‖ ^ 2) = 1)
    (hz : ∀ x ∈ layer A B, x ∉ P → sq2 (z x) = 1)

def assigned :=
  spinMap (d := d) A B (spinChoice hP χ z (layerSign h ε) i₀)
    (spinChoice_norm hP χ z _ i₀ hχ hz (layer_sign_sq h ε))

lemma assigned_support : NoInterior (d := d) (A ∪ B) (assigned h ε hP χ z i₀ hχ hz) :=
  spinMap_support _ _

lemma holes_free (hP : P ⊆ layer A B) (ζ : TJConf (V d L)) :
    Disjoint (holes ζ) P ↔ ∀ z ∈ holes (restrConf (layer A B) ζ), z.val ∉ P := by
  rw [Finset.disjoint_left]
  constructor
  · exact fun hh z he => hh ((mem_holes ζ z.val).mpr ((mem_holes (restrConf (layer A B) ζ) z).mp he))
  exact fun hh x hx he => hh ⟨x,hP he⟩ ((mem_holes _ _).mpr ((mem_holes ζ x).mp hx)) he

def projectedJoint :=
  jointWaveFixed h (localRows A (interiorSign (d := d) ε 1 A) u)
    (localRows B (interiorSign (d := d) ε (prefixSign (d := d) A) B) v)
    h₁ h₂ φ φ' ψ hw hγ hγ' P χ z

set_option maxHeartbeats 1500000 in
include h₀ in
/-- Every component of the projected joint wave, including the square
root of the sea weight, in the electronic sign convention. -/
theorem joint_amplitude (ζ : TJConf (V d L)) (i : ι) (j : κ)
    (E : ↥A.powerset) (Q : ↥B.powerset)
    (S : Finset ↥(layer A B)) (t : Finset (residual A B) × ξ) :
    projectedJoint h ε u v h₁ h₂ hw hγ hγ' χ z ζ ((i,E),(j,Q),S,t) =
      (Real.sqrt (seaWeight (seaInput hγ hγ') S) : ℂ) *
      LocalGauge.gauged (wholeGauge h ε)
        (erasedWave (layerDefectIso h₁ h₂ φ φ' ψ hw) (seaDet (seaInput hγ hγ') S)
          (assigned h ε hP χ z i₀ hχ hz) (u i) (v j) E.val Q.val t) ζ := by
  rw [LocalGauge.gauged,erasedWave,triple_emb h,← mul_assoc (wholeGauge h ε ζ : ℂ),
    ← Complex.ofReal_mul,whole_factor,raw,occupy_holes,assigned,spinMap_fill]
  simp only [projectedJoint,jointWaveFixed,WithLp.ofLp_toLp]
  by_cases hf : Disjoint (holes ζ) P
  · rw [ite_eq_left hf,spinChoice,ite_eq_left ((holes_free hP ζ).mp hf)]
    simp only [localRows,map_smul,LinearMap.smul_apply,unwrapWedge_smul,PiLp.smul_apply,
      smul_eq_mul,Complex.ofReal_mul,restrConf]
    have hh : (layerSign h ε (restrConf (layer A B) ζ) : ℂ)^2 = 1 := by
      rw [sq,← Complex.ofReal_mul,layer_sign_sq,Complex.ofReal_one]
    ring_nf
    rw [hh,mul_one]
  rw [ite_eq_right hf,unwrapWedge_eq_zero_of_mem_free h₁ h₂ hw h₀ _
    (mt (holes_free hP ζ).mpr hf),zero_mul,mul_zero,mul_zero]

end ExactHubbard.Coherent
