-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LocalFactors
public import ExactHubbard.SpinAssignment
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}

def wholeGauge (h : Disjoint A B) (ε : V d L → Bool) :=
  blockGauge (triSign h) (colourWeight 1 ε (triSign h))
    (ordered (d := d) (A ∪ B) ∅ * ordered (d := d) A ∅)

lemma whole_local (h : Disjoint A B) {ε : V d L → Bool}
    (he : ∀ x y, (torusGraph d.toNat L).Adj x y → ε x ≠ ε y) :
    IsLocalGauge (torusGraph d.toNat L) (wholeGauge h ε) := by
  apply colour_gauge _ he (one_mul 1)
  rw [mul_mul_mul_comm,ordered_sq,ordered_sq,mul_one]

lemma weight_tri (h : Disjoint A B) (w : V d L → ℝ) (ζ : TJConf (V d L)) :
    (∏ x ∈ holes ζ, w x) =
    (∏ x ∈ holes (restrConf A ζ), w x.val) * (∏ y ∈ holes (restrConf B ζ), w y.val) *
      (∏ z ∈ holes (restrConf (layer A B) ζ), w z.val) := by
  have hh := holes_triJoinT h (restrConf A ζ) (restrConf B ζ) (restrConf (layer A B) ζ)
  rw [triJoinT_restrConf] at hh
  rw [hh,triJoinS,Tensor.prod_joinS,Tensor.prod_joinS]
  rfl

lemma whole_factor (h : Disjoint A B) (ε : V d L → Bool) (ζ : TJConf (V d L)) :
    wholeGauge h ε ζ * triOrder (d := d) A B (emb ζ) =
      triGauge h ζ * interiorSign (d := d) ε 1 A (restrConf A ζ) *
      interiorSign (d := d) ε (prefixSign (d := d) A) B (restrConf B ζ) *
      layerSign h ε (restrConf (layer A B) ζ) := by
  rw [← slice_first h ε,← slice_second h ε,wholeGauge,blockGauge,
    weight_tri h _ ζ,mul_assoc,mul_right_comm _ _ (triOrder (d := d) A B (emb ζ)),
    tri_orient h ζ]
  unfold triGauge layerSign sliceSign
  ring

def singleGauge (A : SetOfSites d L) (ε : V d L → Bool) (t : ℝ) :=
  blockGauge (regionGlueSign A) (colourWeight t ε (regionGlueSign A))
    (ordered (d := d) A ∅)

lemma single_local (A : SetOfSites d L) {ε : V d L → Bool}
    (he : ∀ x y, (torusGraph d.toNat L).Adj x y → ε x ≠ ε y) {t : ℝ} (ht : t*t = 1) :
    IsLocalGauge (torusGraph d.toNat L) (singleGauge (d := d) A ε t) :=
  colour_gauge _ he ht (ordered_sq _ _)

def outerSign (ε : V d L → Bool) (t : ℝ) (A : SetOfSites d L) :=
  sliceSign (d := d) (regionGlueSign A) (colourWeight t ε (regionGlueSign A)) Aᶜ

lemma single_factor (A : SetOfSites d L) (ε : V d L → Bool) (t : ℝ)
    (a : TJConf ↥A) (b : TJConf ↥Aᶜ) :
    let ζ := Tensor.joinT (regionEquiv A) a b
    regionGauge A ζ * singleGauge (d := d) A ε t ζ =
      ordered (d := d) A (emb ζ) * interiorSign (d := d) ε t A a * outerSign (d := d) ε t A b := by
  intro ζ
  have ha : occupy (d := d) A a = emb ζ ∩ Swap.sites A := by
    have he : restrConf A ζ = a := funext fun x => Tensor.joinT_inl (regionEquiv A) a b x
    rw [← he,occupy_restrict]
  have hb : occupy (d := d) Aᶜ b = emb ζ \ Swap.sites A := by
    have he : restrConf Aᶜ ζ = b := funext fun x => Tensor.joinT_inr (regionEquiv A) a b x
    rw [← he,occupy_restrict]
    ext ⟨x,s⟩; simp [Swap.sites_mem]
  let s := regionGlueSign A
  let w := colourWeight t ε s
  have hw : (∏ x ∈ holes ζ, w x) = (∏ x ∈ holes a, w x.val) * (∏ y ∈ holes b, w y.val) := by
    unfold ζ
    rw [Tensor.holes_joinT,Tensor.prod_joinS]
    rfl
  have h := orient_cut s A (emb ζ) (fun _ hx _ hy => region_out hx hy)
  rw [← ha,← hb] at h
  unfold singleGauge blockGauge interiorSign outerSign sliceSign regionGauge
  rw [← mul_assoc,pairGauge_sq,one_mul,hw]
  have h' : ordered (d := d) A ∅ * orient (liftSign s) (emb ζ) =
      ordered (d := d) A (emb ζ) *
       (orient (liftSign s) (occupy A a) * orient (liftSign s) (occupy Aᶜ b)) := by
    linear_combination (ordered (d := d) A ∅ * ordered (d := d) A (emb ζ)) * h -
      (ordered (d := d) A ∅ * orient (liftSign s) (emb ζ)) * ordered_sq (d := d) A (emb ζ) +
      (ordered (d := d) A (emb ζ) * (orient (liftSign s) (occupy A a) *
        orient (liftSign s) (occupy Aᶜ b))) * ordered_sq (d := d) A ∅
  rw [h']
  dsimp only [s,w]
  ring

end ExactHubbard.Coherent
