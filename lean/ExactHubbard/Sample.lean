-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExchangeMeasure
public import ExactHubbard.JointForm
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

open HubbardCoexistence.Phys.Measurement Reading MeasureTheory
open HubbardDoping.Body HubbardDoping.Spin
variable {d : Dim} {L : ℕ} [NeZero L] {A : Region d L}
    {τ : ℝ} {P : Finset (Region d L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hτ : 0 < τ) (hp : (P : Set (Region d L)).PairwiseDisjoint id) (ha : ∀ D ∈ P, D ⊆ Aᶜ)

variable (cell : ↥Aᶜ → ι) (ω : ReadSpace A τ P ι)

def spinRead (cell : ↥Aᶜ → ι) (ω : ι → Label ↥Aᶜ) :
    ExtRow A →ₗ[ℂ] Fock ↥Aᶜ where
  toFun f := exteriorAmp cell f ω
  map_add' f g := exteriorAmp_add cell f g ω
  map_smul' c f := exterior_linear cell f c ω

def sample (cell : ↥Aᶜ → ι) (ω : ReadSpace A τ P ι) :
    (TJConf (V d L) → ℂ) →ₗ[ℂ] SideRow A where
  toFun f a := spinRead cell ω.2 (fiber A a (LocalReading.smoothOp τ P ω.1 (WithLp.toLp 2 f)))
  map_add' f g := by
    funext x
    simp only [WithLp.toLp_add,map_add,Pi.add_apply]
  map_smul' c f := by
    funext x
    simp only [WithLp.toLp_smul,map_smul,Pi.smul_apply,RingHom.id_apply]

theorem sample_coord (F : TJConf (V d L) → EuclideanSpace ℂ κ) (i : κ) :
    sample cell ω (fun ζ => F ζ i) = readFock A cell F ω i := by
  funext a
  change spinRead cell ω.2 (fiber A a (LocalReading.smoothOp τ P ω.1 (coordAmp F i))) = _
  rw [← coordAmp_readWave]
  rfl

include hp ha in
theorem sample_fiber (f : TJConf (V d L) → ℂ) (a : TJConf ↥A) :
    sample cell ω f a = spinRead cell ω.2
      (readExterior A ω.1 (fun b => (regionGauge A (splice A a b):ℂ) * f (splice A a b))) := by
  change spinRead cell ω.2 (fiber A a (LocalReading.smoothOp τ P ω.1 (WithLp.toLp 2 f))) = _
  rw [← read_fiber hp ha]
  rfl

def countSlice (q : ℤ) (f : TJConf (V d L) → ℂ) (ζ : TJConf (V d L)) :=
  if ((holes ζ).card:ℤ) = q then f ζ else 0

lemma smooth_count (s : ReadOutcome d L τ P) (q : ℤ) (f : TJConf (V d L) → ℂ)
    (ζ : TJConf (V d L)) :
    LocalReading.smoothOp τ P s (WithLp.toLp 2 (countSlice q f)) ζ =
      if ((holes ζ).card:ℤ) = q then LocalReading.smoothOp τ P s (WithLp.toLp 2 f) ζ else 0 := by
  rw [LocalReading.smoothOp_apply,LocalReading.smoothOp_apply]
  simp only [readWave,realMatAct,WithLp.ofLp_toLp,countSlice]
  split
  · rename_i hx
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases he : holes ζ = holes η
    · rw [← he,ite_eq_left hx]
    simp [readConfMat_eq_zero_of_holes_ne d L τ P s he]
  rename_i hx
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases he : holes ζ = holes η
  · rw [← he,ite_eq_right hx,smul_zero]
  simp [readConfMat_eq_zero_of_holes_ne d L τ P s he]

lemma sample_count (q : ℤ) (f : TJConf (V d L) → ℂ) (a : TJConf ↥A) (Y : Finset ↥Aᶜ) :
    sample cell ω (countSlice q f) a Y =
      if (Y.card:ℤ) + (holes a).card = q then sample cell ω f a Y else 0 := by
  have hs (σ : Cfg ↥Aᶜ) :
      ((holes (splice A a (HubbardDoping.mkConf Y σ))).card : ℤ) =
        (Y.card:ℤ) + (holes a).card := by
    rw [splice,Tensor.holes_joinT,Tensor.card_joinS,HubbardDoping.holes_mkConf,Nat.cast_add,add_comm]
  simp only [sample,spinRead,fiber,LinearMap.coe_mk,AddHom.coe_mk,exteriorAmp,WithLp.ofLp_toLp,
    ampl,HubbardDoping.holeVec_eq,smooth_count,hs]
  split <;> rename_i h <;> simp [h]

end ExactHubbard.Coherent
