-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockConfig
public import WeakExchange.JointStateReduced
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

open HubbardDoping.Spin HubbardTexture
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {P : SetOfSites d L} {ξ : Type} [Fintype ξ]

def spinMap (A B : SetOfSites d L) (F : TJConf ↥(layer A B) → EuclideanSpace ℂ ξ)
    (hF : ∀ S, (∑ ζ, if holes ζ = S then ‖F ζ‖^2 else 0) = 1) :
    Spins (d := d) (A ∪ B) ↥(layer A B) ξ where
  holes := Function.extend (occupy (d := d) (layer A B)) holes (fun _ => ∅)
  amp := Function.extend (occupy (d := d) (layer A B)) F 0
  norm := by
    intro S
    refine Eq.trans ?_ (hF S)
    symm
    refine Fintype.sum_of_injective _ (occupy_injective (d := d) (layer A B)) _ _ ?_ ?_
    · intro Y hy
      simp [Function.extend_apply' _ _ _ hy]
    intro ζ
    rw [(occupy_injective (d := d) (layer A B)).extend_apply,
        (occupy_injective (d := d) (layer A B)).extend_apply]
    split_ifs <;> rfl
  single := by
    intro Y x _ h₀ h₁
    apply Function.extend_apply'
    rintro ⟨ζ,rfl⟩
    rw [occupy,mem_emb] at h₀ h₁
    exact absurd (h₀.symm.trans h₁) (by decide)

lemma spinMap_support (F : TJConf ↥(layer A B) → EuclideanSpace ℂ ξ)
    (hF : ∀ S, (∑ ζ, if holes ζ = S then ‖F ζ‖^2 else 0) = 1) :
    NoInterior (d := d) (A ∪ B) (spinMap A B F hF) := by
  intro Y hy
  apply Function.extend_apply'
  rintro ⟨ζ,rfl⟩
  apply hy
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨x,s⟩ hx ha
  have h := (Swap.sites_mem _ x s).mp (occupy_subset (d := d) ζ hx)
  simp only [mem_layer] at h
  simp [Swap.sites_mem,h.1,h.2] at ha

lemma spinMap_fill (F : TJConf ↥(layer A B) → EuclideanSpace ℂ ξ)
    (hF : ∀ S, (∑ ζ, if holes ζ = S then ‖F ζ‖^2 else 0) = 1)
    {η : Type} [Fintype η] [DecidableEq η] (u : Fock (↥(layer A B) ⊕ η))
    (ζ : TJConf ↥(layer A B)) (t : Finset η × ξ) :
    (spinMap (d := d) A B F hF).fill u (occupy (layer A B) ζ) t =
      unwrapWedge u (holes ζ) t.1 * F ζ t.2 := by
  simp only [Spins.fill,spinMap,WithLp.ofLp_toLp,
    (occupy_injective (d := d) (layer A B)).extend_apply]

variable (hP : P ⊆ layer A B) (χ : Cfg ↥P → EuclideanSpace ℂ ξ) (v : V d L → Spinor)
    (r : TJConf ↥(layer A B) → ℝ)

/-- On the hole sets that cannot occur, supply a unit vector
so that the spin map is an isometry on the entire space. -/
def spinChoice (hP : P ⊆ layer A B) (χ : Cfg ↥P → EuclideanSpace ℂ ξ)
    (v : V d L → Spinor) (r : TJConf ↥(layer A B) → ℝ) (i : ξ)
    (ζ : TJConf ↥(layer A B)) : EuclideanSpace ℂ ξ :=
  if ∀ z ∈ holes ζ, z.val ∉ P then
    ((r ζ : ℂ) * layerSpinFactor P v ζ) • χ (fun z => (ζ ⟨z.val,hP z.property⟩).getD 0)
  else if ζ = HubbardDoping.mkConf (holes ζ) 0 then EuclideanSpace.single i 1 else 0

theorem spinChoice_norm (i : ξ) (hχ : (∑ σ, ‖χ σ‖ ^ 2) = 1)
    (hv : ∀ z ∈ layer A B, z ∉ P → sq2 (v z) = 1)
    (hr : ∀ ζ, r ζ * r ζ = 1) (S : Finset ↥(layer A B)) :
    (∑ ζ, if holes ζ = S then ‖spinChoice hP χ v r i ζ‖^2 else 0) = 1 := by
  by_cases hs : ∀ z ∈ S, z.val ∉ P
  · refine Eq.trans ?_ ((sum_layer_conf_spin hP hv hs (fun σ => ‖χ σ‖^2)).trans hχ)
    refine Finset.sum_congr rfl fun ζ _ => ?_
    by_cases he : holes ζ = S
    · have hz : ∀ z ∈ holes ζ, z.val ∉ P := he.symm ▸ hs
      have ha : ‖(r ζ : ℂ)‖^2 = 1 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,hr]
      rw [ite_eq_left he,ite_eq_left he,spinChoice,ite_eq_left hz,norm_smul,
        norm_mul,mul_pow,mul_pow,ha,one_mul,mul_comm]
    simp only [ite_eq_right he]
  rw [Finset.sum_eq_single (HubbardDoping.mkConf S 0)]
  · simp only [spinChoice,HubbardDoping.holes_mkConf,ite_eq_right hs]
    simp
  · intro ζ _ hn
    by_cases he : holes ζ = S
    · simp only [spinChoice,he,ite_eq_right hs,ite_eq_right hn,norm_zero]
      norm_num
    rw [ite_eq_right he]
  simp

end ExactHubbard.Coherent
