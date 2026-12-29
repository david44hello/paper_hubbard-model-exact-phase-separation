-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeasuredInterior
public import WeakExchange.JointReadLabels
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

abbrev ExtRow (A : Region d L) := TJConf ↥Aᶜ → ℂ

def fiber (A : Region d L) (x : TJConf ↥A) : Amp (V d L) →ₗ[ℂ] ExtRow A where
  toFun φ z := (regionGauge A (splice A x z) : ℂ) * φ (splice A x z)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def anchor (A : Region d L) : TJConf ↥A := fun _ => none

def embedAt (A : Region d L) : ExtRow A →ₗ[ℂ] Amp (V d L) where
  toFun f := WithLp.toLp 2 fun η =>
    if restrConf A η = anchor A then (regionGauge A η:ℂ) * f (restrConf Aᶜ η) else 0
  map_add' _ _ := by ext η; by_cases he : restrConf A η = anchor A <;> simp [he,mul_add]
  map_smul' _ _ := by ext η; by_cases he : restrConf A η = anchor A <;> simp [he,mul_left_comm]

lemma embed_splice (A : Region d L) (f : ExtRow A) (x : TJConf ↥A) (z : TJConf ↥Aᶜ) :
    embedAt A f (splice A x z) =
      if x = anchor A then (regionGauge A (splice A x z):ℂ) * f z else 0 := by
  have he : restrConf Aᶜ (splice A x z) = z :=
    funext fun i => Tensor.joinT_inr (regionEquiv A) x z i
  simp only [embedAt,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,he,
    show restrConf A (splice A x z) = x from restr_join A x z]

lemma embed_inner (A : Region d L) (f g : ExtRow A) :
    ⟪embedAt A f,embedAt A g⟫_ℂ = ∑ z, ⟪f z,g z⟫_ℂ := by
  rw [PiLp.inner_apply,sum_splice A,Finset.sum_eq_single (anchor A)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [embed_splice,↓reduceIte,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    rw [mul_mul_mul_comm,← Complex.ofReal_mul,regionGauge_sq,Complex.ofReal_one,one_mul]
  · intro x _ hx
    simp [embed_splice,hx]
  simp

lemma fiber_embed (A : Region d L) (f : ExtRow A) :
    fiber A (anchor A) (embedAt A f) = f := by
  funext z
  change (regionGauge A (splice A (anchor A) z) : ℂ) * embedAt A f (splice A (anchor A) z) = _
  rw [embed_splice,ite_eq_left rfl,← mul_assoc,← Complex.ofReal_mul,regionGauge_sq,
    Complex.ofReal_one,one_mul]

lemma embed_fiber (A : Region d L) (x : TJConf ↥A) (φ : Amp (V d L)) :
    embedAt A (fiber A x φ) = insideUnit A x (anchor A) φ := by
  ext η
  obtain ⟨a,z,rfl⟩ := Tensor.exists_joinT (regionEquiv A) η
  change embedAt A _ (splice A a z) = insideUnit A x (anchor A) φ (splice A a z)
  rw [embed_splice,insideUnit_apply]
  split
  · simp only [fiber,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_mul]
    ring
  rfl

def readExterior (A : Region d L) (s : ReadOutcome d L τ P) : ExtRow A →ₗ[ℂ] ExtRow A :=
  (fiber A (anchor A)).comp ((LocalReading.smoothOp τ P s).toLinearMap.comp (embedAt A))

include hp ha in
lemma read_fiber (s : ReadOutcome d L τ P) (x : TJConf ↥A) (φ : Amp (V d L)) :
    readExterior A s (fiber A x φ) = fiber A x (LocalReading.smoothOp τ P s φ) := by
  have eq := congrArg (fun T : Amp (V d L) →L[ℂ] Amp (V d L) => T φ)
    (LocalReading.smoothOp_comm hp ha _ (insideUnit_comm A x (anchor A)) s).eq
  change insideUnit A x (anchor A) (LocalReading.smoothOp τ P s φ) =
    LocalReading.smoothOp τ P s (insideUnit A x (anchor A) φ) at eq
  change fiber A (anchor A) (LocalReading.smoothOp τ P s (embedAt A (fiber A x φ))) = _
  rw [embed_fiber,← eq,← embed_fiber,fiber_embed]

include hp ha in
lemma embed_read (s : ReadOutcome d L τ P) (f : ExtRow A) :
    embedAt A (readExterior A s f) = LocalReading.smoothOp τ P s (embedAt A f) := by
  have hx := read_fiber hp ha s (anchor A) (embedAt A f)
  rw [fiber_embed] at hx
  have he := congrArg (fun T : Amp (V d L) →L[ℂ] Amp (V d L) => T (embedAt A f))
    (LocalReading.smoothOp_comm hp ha _ (insideUnit_comm A (anchor A) (anchor A)) s).eq
  rw [hx,embed_fiber]
  refine Eq.trans he ?_
  change LocalReading.smoothOp τ P s (insideUnit A (anchor A) (anchor A) (embedAt A f)) = _
  rw [← embed_fiber,fiber_embed]

include hτ hp ha in
theorem exterior_inner (f g : ExtRow A) :
    (∑ s : ReadOutcome d L τ P, ∑ z, ⟪readExterior A s f z,readExterior A s g z⟫_ℂ) =
      ∑ z, ⟪f z,g z⟫_ℂ := by
  simp_rw [← embed_inner A,embed_read hp ha]
  exact LocalReading.sum_inner_of_isometry (LocalReading.smoothOp τ P)
    (LocalReading.smoothOp_norm hτ hp) (embedAt A f) (embedAt A g)

end ExactHubbard.Coherent
