-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
public import ExactHubbard.TorusGrand
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L q : ℕ} [NeZero L] {Z : Interaction d} {a₀ U μ ρ δ C ε b : ℝ}

lemma shift_energy (f : Ensemble d L) (Z : Interaction d) (U a₀ μ m : ℝ)
    (A : Region d L) (κ : V d L → ℝ) :
    f.energy Z U a₀ m A κ = f.energy Z U a₀ μ A κ +
      (-(m-μ)) * f.avg (chargeOp (d := d) A) := by
  rw [Ensemble.energy,Ensemble.energy,Ensemble.avg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold grand
  ring

lemma mean_volume (hu : 0 < U) (P : Law (Draw d q)) (O : Region d L) :
    P.mean (fun t => regionVol (d := d) U (shift O t)) ∈ Set.Icc (0:ℝ) (volume d U L) := by
  have hr := polaronR_pos d hu
  constructor
  · rw [← P.mean_const 0]
    exact P.mean_le fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [← P.mean_const (volume d U L)]
  refine P.mean_le fun t _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [← sites_card]
  exact Finset.card_le_card (Finset.subset_univ _)

lemma defects_nonneg (f : Ensemble d L) (q : ℕ) (O : Region d L) : 0 ≤ f.defects q O := by
  refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => ?_
  simp only [expect,localVacancies,localDoublons,LinearMap.add_apply,inner_add_right,
    LinearMap.sum_apply,inner_sum,Complex.add_re,Complex.re_sum]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => emptyOp_expect_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _)

lemma low_numerical {a s n D r κ E x v V η δ C ε y m m' p p' : ℝ}
    (hV : 0 < V) (hv : v ∈ Set.Icc (0:ℝ) V)
    (hs : 0 < s) (hn : 0 ≤ n) (hD : 0 ≤ D)
    (hC : 0 < C) (he : 0 ≤ ε) (hr : 0 < r)
    (hη : 0 < η) (hδ : 2*η ≤ δ)
    (hp : -p+(m-m')*x-η ≤ -p') (ha : a / V ≤ 2*x)
    (h : -p'*v - η*V - C/s*D - C*(ε+1/r+a/V)*n - κ ≤ E) :
    -p*v + (m-m')*(x*v-y) - 2*C/s*D - 2*C*(ε+1/r+x)*n - κ - δ*V ≤
      E + (-(m-m'))*y := by
  have he' : ε + 1/r + a/V ≤ 2*(ε+1/r+x) := by
    linarith only [ha,he,show 0 < 1/r by positivity]
  have hcut := mul_le_mul_of_nonneg_right he' (mul_nonneg hC.le hn)
  have hcost : 0 ≤ C/s*D := by positivity
  rw [mul_div_assoc 2 C s]
  linarith only [h,hcut,hcost,mul_le_mul_of_nonneg_right hp hv.1,
    mul_le_mul_of_nonneg_left hv.2 hη.le,mul_le_mul_of_nonneg_right hδ hV.le]

theorem low_transfer (hu : 0 < U) (H : Contacts Z U b)
    {η p : ℝ} (hη : 0 < η) (hδ : 2*η ≤ δ)
    (hC : 0 < C) (he : 0 ≤ ε) (hs : 0 < (q:ℝ)/polaronR d U)
    (hp : -H.p+(H.m-H.m')*lower d b-η ≤ -p)
    {O : Region d L} {P : Law (Draw d q)} {κ : V d L → ℝ} {f φ : Ensemble d L}
    (hφ : φ.avg (localVacancies Finset.univ) / volume d U L ≤ 2*lower d b)
    (h : LowBound Z U H.a₀ ε H.m' p C q O P κ f φ η) :
    LowLineBound H ε (2*C) δ q O P κ f := by
  have hr := polaronR_pos d hu
  have hv := div_pos (torusSites_pos_real d (L := L)) (pow_pos hr d.toNat)
  unfold LowLineBound
  dsimp only
  simp_rw [shift_energy f Z U H.a₀ H.m' H.m,Law.mean_add,Law.mean_scale]
  rw [mul_assoc (2*C*_) (_ ^ (d.toNat-1))]
  refine low_numerical hv (mean_volume hu P O) hs (by positivity)
    (defects_nonneg f q O) hC he hr hη hδ hp hφ ?_
  unfold LowBound at h
  dsimp only at h
  rwa [← mul_assoc (C*_) (_ ^ (d.toNat-1))]

end ExactHubbard.Leaf
