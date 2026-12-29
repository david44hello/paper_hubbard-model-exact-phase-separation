-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterReduction
public import FixedU.FlexRefScale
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

open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Outside (unifSiteLaw)
open Exterior (readings root)
open GlueAverage.Defect (totalCap factor_pos)

theorem family_loss_small {w η τ δ : ℝ} (hw : 0 < w) (hη : 0 < η) (ht : 0 < τ) (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q s : ℕ} [NeZero L] [NeZero (readings R)] [Mesh],
      Exterior.LengthBounds (root R) R s q (Exterior.side R) (readings R) →
      2 ≤ readings R → 1 ≤ Exterior.side R → 20*(2*Exterior.side R+2) ≤ L →
      ∀ {ι : Type} [Fintype ι] (g : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), R^2 * kinetic .d3 Finset.univ g + occupation .d3 Finset.univ g ≤
        totalCap * vol .d3 R (Finset.univ : Region .d3 L) →
      Exterior.factor w η * (∑ i, Flex.refLoss (Exterior.side R) τ (coord g i)) ≤
        δ * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,h⟩ := refLoss_bound
  let F := Exterior.factor w η
  have hf : 0 < F := factor_pos hw hη
  let A := fun x : ℝ => C/τ * (2*x)^2 + 13/τ * x
  have hu : Tendsto (fun R => F * A (1/root R) * totalCap) atTop (𝓝 0) := by
    have ht' : Tendsto (fun R => 1/root R) atTop (𝓝 0) := by
      simp only [one_div]; exact Exterior.root_grows.inv_tendsto_atTop
    have hc : Continuous A := by unfold A; fun_prop
    simpa [A] using (((hc.tendsto 0).comp ht').const_mul F).mul_const totalCap
  filter_upwards [hu.eventually (gt_mem_nhds hd),eventually_gt_atTop (0:ℝ),
    Exterior.root_grows.eventually_gt_atTop 0] with R hu' hr hroot
  intro L q s _ _ _ hlen hN hl hL ι inst g hmass
  let a := 1/root R
  have ha : 0 < a := by unfold a; positivity
  have hside : (Exterior.side R:ℝ)/R ≤ 2*a := by
    simpa only [a,div_eq_mul_inv,one_mul] using hlen.side_ratio
  have hk : C/τ * ((Exterior.side R:ℝ)/R)^2 ≤ A a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hside 2)
      (by positivity : 0 ≤ C/τ)).trans (le_add_of_nonneg_right (by positivity))
  have ho : 13/(τ*(readings R:ℝ)) ≤ A a := by
    rw [show 13/(τ*(readings R:ℝ)) = 13/τ * (1/(readings R:ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left hlen.read_inv (by positivity : 0 ≤ 13/τ)).trans
      (le_add_of_nonneg_left (by positivity))
  have hk₀ : 0 ≤ kinetic .d3 Finset.univ g :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
  have ho₀ : 0 ≤ occupation .d3 Finset.univ g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h hN hl hL ht hr (coord g i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h₁
  have h₂ : (∑ i, kinetic .d3 Finset.univ (coord g i)) = kinetic .d3 Finset.univ g :=
    kinetic_register _ g
  have h₃ : (∑ i, occupation .d3 Finset.univ (coord g i)) = occupation .d3 Finset.univ g :=
    occupation_register _ g
  rw [h₂,h₃] at h₁
  have hsum := h₁.trans (add_le_add
    (mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg R) hk₀))
    (mul_le_mul_of_nonneg_right ho ho₀))
  rw [← mul_add] at hsum
  have hA : 0 ≤ A a := by unfold A; positivity
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hmass hA))
    hf.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu'.le (volume_pos .d3 L hr).le


lemma total_bound_vector {L : ℕ} [NeZero L] {R : ℝ} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι}
    (ht : IsEvenTorusSize L) (hR : 0 < R) (hn : nsq f = 1)
    (ho : occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L))
    (he : surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ vol .d3 R (Finset.univ : Region .d3 L)) :
    R^2 * kinetic .d3 Finset.univ f + occupation .d3 Finset.univ f ≤
      totalCap * vol .d3 R (Finset.univ : Region .d3 L) := by
  have hμ : kappaConst .d3 ≤ kappaConst .d3+1 := by linarith
  have hv := (volume_pos .d3 L hR).le
  have hocc : 0 ≤ occupation .d3 Finset.univ f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnV := ho.trans (mul_le_of_le_one_left hv (Sec1.rhoStar_lt_one .d3).le)
  have hμn := (mul_le_mul_of_nonneg_right hμ hocc).trans
    (mul_le_mul_of_nonneg_left hnV (by linarith [Sec1.kappaConst_pos .d3]))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    FixedU.singlets_linear ht Finset.univ (coord f i)
  rw [← Finset.mul_sum,sum_mass,hn,mul_one] at hs
  have heq : (∑ i, singlets .d3 Finset.univ (coord f i)) = singlets .d3 Finset.univ f :=
    singlets_register _ f
  rw [heq] at hs
  have hx : singlets .d3 Finset.univ f / R^Dim.d3.toNat ≤
      Dim.d3.toReal * vol .d3 R (Finset.univ : Region .d3 L) :=
    (div_le_div_of_nonneg_right hs (by positivity)).trans_eq
      (mul_div_assoc _ _ _)
  have hbdy : boundary .d3 L Finset.univ = ∅ := by simp [boundary]
  rw [surface_local_eq .d3 ht.1,hbdy,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul,
    zero_div,sub_zero,localGrand,hn,mul_one,mul_div_assoc] at he
  have hbg := mul_nonneg (Sec1.exchangeDensity_pos .d3).le hv
  unfold totalCap vol at *
  linarith only [he,hμn,hx,hbg,hnV,hv]

end ExactHubbard.Coherent
