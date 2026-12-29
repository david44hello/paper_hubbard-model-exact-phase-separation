-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Readout
public import FixedU.PriceZ
public import WeakExchange.MixedObservable
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace

variable {d : Dim} {L h : ℕ} [NeZero L] {ψ : Vec d L}

lemma vac_emb (η : TJConf (V d L)) : vacant (d := d) (emb η) = holes η := Sec5.emb_emptySites η

lemma gauged_mask (g : TJConf (V d L) → ℝ) (ψ : Vec d L) (θ : SetOfSites d L → ℝ) :
    LocalGauge.gauged g (maskHoles (d := d) θ ψ) = labelState (LocalGauge.gauged g ψ) θ := by
  funext η
  simp only [LocalGauge.gauged,maskHoles,WithLp.ofLp_toLp,labelState,weigh,Function.comp_apply,
    Complex.real_smul,vac_emb (d := d)]
  ring

lemma read_gauged (g : TJConf (V d L) → ℝ) (hg : ∀ η, g η * g η = 1)
    (hp : ψ ∈ projectedSpace (V d L)) (β : SetOfSites d L → ℝ) :
    readCost (torusGraph d.toNat L) 1 β (LocalGauge.gauged g ψ) =
    ∑ X, ‖ψ X‖^2 * (hopPrice (torusGraph d.toNat L) β (vacant (d := d) X) / 2) := by
  unfold readCost
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  · simp only [LocalGauge.gauged,vac_emb (d := d),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,sq (g η),hg,one_mul]
    ring

def grandTJ (d : Dim) {L : ℕ} [NeZero L] (J c : ℝ) (ψ : Vec d L) :=
  expect (tJOp (torusGraph d.toNat L) J) ψ + c * ‖ψ‖^2

theorem split_tj (ht : IsEvenTorusSize L) (hp : ψ ∈ sectorP d L h)
    (J c : ℝ) (β : SetOfSites d L → ℝ) :
    grandTJ d J c (maskHoles (d := d) (Real.cos ∘ β) ψ) +
    grandTJ d J c (maskHoles (d := d) (Real.sin ∘ β) ψ) ≤
    grandTJ d J c ψ + ∑ X, ‖ψ X‖^2 * (hopPrice (torusGraph d.toNat L) β
      (vacant (d := d) X) / 2) := by
  let G := torusGraph d.toNat L
  obtain ⟨g,hg⟩ := exists_localGauge G (torus_bipartite d.toNat L ht.2)
  have eq (φ : Vec d L) (hφ : φ ∈ projectedSpace (V d L)) :
      grandTJ d J c φ = grand (stdSign _) G 1 J c (LocalGauge.gauged g φ) := by
    rw [grandTJ,grand,LocalGauge.expect_tJOp hg.toIsVacancyGauge J hφ,
      LocalGauge.nsq_gauged hg.sq_one hφ,one_pow,one_mul]
  rw [eq _ (mask_sector hp _).1, eq _ (mask_sector hp _).1, eq _ hp.1,
    gauged_mask,gauged_mask, ← read_gauged g hg.sq_one hp.1 β]
  exact single_read _ _ _ _ _ _ _

def angleCost (Z : Perturbation d) (β : SetOfSites d L → ℝ) (X : SetOfSites d L) :=
  hopPrice (torusGraph d.toNat L) β X / 2 + 2 * totalPrice Z X β

lemma mask_one (ψ : Vec d L) : maskHoles (d := d) (fun _ => 1) ψ = ψ := by
  ext X; simp [maskHoles]

lemma mask_twice (ψ : Vec d L) (u v : SetOfSites d L → ℝ) :
    maskHoles (d := d) u (maskHoles (d := d) v ψ) =
      maskHoles (d := d) (fun X => u X * v X) ψ := by
  ext X; simp [maskHoles,mul_assoc]

lemma perturb_cost (Z : Perturbation d) (ψ : Vec d L) (β : SetOfSites d L → ℝ) :
    cost Z 1 ψ β (fun _ => 1) =
    ∑ X, ‖ψ X‖^2 * (2 * totalPrice Z (vacant (d := d) X) β) := by
  unfold cost totalPrice
  simp only [mask_one,one_pow,mul_one,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun S _ => ?_
  ring

lemma grand_decomposition (Z : Perturbation d) (J m : ℝ) (h : ℕ)
    (ψ : Vec d L) (θ : SetOfSites d L → ℝ) :
    grandZ Z J m h (maskHoles (d := d) θ ψ) =
      grandTJ d J (2*d.toReal*h - Z.F J L 0 - m*h) (maskHoles (d := d) θ ψ) + zEnergy Z 1 ψ θ := by
  simp only [grandZ,grandTJ,zEnergy,Perturbation.ham,Perturbation.total,expect,LinearMap.add_apply,
    LinearMap.sum_apply,inner_add_right,inner_sum,Complex.add_re,Complex.re_sum,one_pow,one_mul]
  ring

theorem one_read (Z : Perturbation d) (ht : IsEvenTorusSize L) (hp : ψ ∈ sectorP d L h)
    (J m : ℝ) (β : SetOfSites d L → ℝ) :
    grandZ Z J m h (maskHoles (d := d) (Real.cos ∘ β) ψ) +
    grandZ Z J m h (maskHoles (d := d) (Real.sin ∘ β) ψ) ≤
    grandZ Z J m h ψ + ∑ X, ‖ψ X‖^2 * angleCost Z β (vacant (d := d) X) := by
  have hz := split_z Z 1 ψ β (fun _ => 1)
  rw [perturb_cost] at hz
  simp only [mul_one] at hz
  have h0 := grand_decomposition Z J m h ψ (fun _ => 1)
  rw [mask_one] at h0
  rw [grand_decomposition,grand_decomposition,h0]
  simp only [angleCost,mul_add,Finset.sum_add_distrib,Function.comp_def]
  have hkin := split_tj ht hp J (2*d.toReal*h - Z.F J L 0 - m*h) β
  simp only [Function.comp_def] at hkin
  linarith only [hz,hkin]

end FixedU
