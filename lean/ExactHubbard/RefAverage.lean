-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftMixture
public import ExactHubbard.ReferenceDensity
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

open FixedU.Spin Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {R U C₀ p μ a₀ ε δ b₁ : ℝ} {Z : Interaction d}
    {f f' F : Ensemble d L} {I B : Region d L}

def refCoeff (d : Dim) (C₀ : ℝ) :=
  2 * cutConst d C₀ + 544 * (d.toNat:ℝ) * ((2*d.toNat+1:ℕ):ℝ)

def boundaryVol (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (I : Region d L) :=
  ((boundary d L I).card : ℝ) / R^d.toNat

lemma refCoeff_nn (d : Dim) (hc : 0 ≤ C₀) : 0 ≤ refCoeff d C₀ := by
  unfold refCoeff cutConst shortFactor
  positivity

lemma cut_fee_le (hu : 0 < U) (hc : 0 ≤ C₀) (B : Region d L) :
    cutFee d U C₀ B ≤ 2 * cutConst d C₀ * boundaryVol d (polaronR d U) B := by
  have hr := polaronR_pos d hu
  have hh : (↑(border (d := d) B).card:ℝ) ≤ 2 * (boundary d L B).card := by
    exact_mod_cast border_card (d := d) B
  have ht : 0 ≤ cutConst d C₀ := by unfold cutConst shortFactor; positivity
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (pow_pos hr _).le) ht).trans_eq ?_
  unfold boundaryVol; ring

lemma ref_edge_le (hu : 0 < U) (B : Region d L) (hd : ∀ x, F.avg (doubleOp x) ≤ 2*exchangeJ U) :
    chargeEdge U F B ≤ 544 * (d.toNat:ℝ) * ((2*d.toNat+1:ℕ):ℝ) *
      boundaryVol d (polaronR d U) B := by
  have ht := Finset.sum_le_sum (s := edgeLayer (d := d) B) fun x _ => hd x
  rw [← avg_sum,Finset.sum_const,nsmul_eq_mul] at ht
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (edge_card B))
    (show 0 ≤ 2 * exchangeJ U by unfold exchangeJ; positivity)
  have hs := mul_le_mul_of_nonneg_left (ht.trans hc)
    (show 0 ≤ 272*(d.toNat:ℝ)*polaronR d U^2 by positivity)
  refine hs.trans_eq ?_
  rw [boundaryVol,← scaled_volume d hu,Nat.cast_mul]
  ring

lemma ref_volume (hu : 0 < U) (B : Region d L)
    (hf : f.energy Z U a₀ μ Finset.univ 0 ≤ (-p+δ)*volume d U L) :
    B.card * (f.energy Z U a₀ μ Finset.univ 0 / torusSites d L) ≤
      (-p+δ) * vol d (polaronR d U) B := by
  have hn := torusSites_pos_real d (L := L)
  have hp := polaronR_pos d hu
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hn.le)
    (Nat.cast_nonneg B.card)).trans_eq ?_
  unfold volume vol
  field_simp

lemma ref_estimate (h : AllowedAt Z L U C₀ b₁ ε μ) (hl : Lowest Z U a₀ μ L p)
    (hδ : δ ≤ 1) (hf : f.energy Z U a₀ μ Finset.univ 0 ≤ (-p+δ)*volume d U L)
    (B : Region d L) (hmean : MeanOf f F) :
    F.energy Z U a₀ μ B 0 + chargeEdge U F B ≤ (-p+δ) * vol d (polaronR d U) B +
      refCoeff d C₀ * boundaryVol d (polaronR d U) B := by
  have hd := (density_bounds h.pos h.radius hmean (doublon_ref h hl hδ hf)).1
  have hh := part_mean h.interaction h.pos h.positive.le h.small.2 h.size B a₀ μ hmean hd
  rw [refCoeff,add_mul]
  linarith only [hh,ref_volume h.pos B hf,ref_edge_le h.pos B hd,cut_fee_le h.pos h.positive.le B]

theorem ref_mean (h : AllowedAt Z L U C₀ b₁ ε μ) (hl : Lowest Z U a₀ μ L p)
    (hδ : δ ≤ 1) (hf : f.energy Z U a₀ μ Finset.univ 0 ≤ (-p+δ)*volume d U L)
    (B : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      (moved f t).energy Z U a₀ μ B 0 + chargeEdge U (moved f t) B) ≤
      (-p+δ) * vol d (polaronR d U) B + refCoeff d C₀ * boundaryVol d (polaronR d U) B := by
  obtain ⟨F,hF,hm⟩ := move_mean f
  simp_rw [← grand_avg,chargeEdge]
  rw [Law.mean_add,Law.mean_scale,hm,hm,grand_avg]
  exact ref_estimate h hl hδ hf B hF

end ExactHubbard.Coherent
