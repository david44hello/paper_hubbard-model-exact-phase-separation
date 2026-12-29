-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HopTotal
public import FixedU.InverseFirst
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B V₀ : Family d L} {U κ : ℝ}

def high (A : Family d L) : Family d L := A - diag A

def generator (U : ℝ) (A : Family d L) : Family d L :=
  fun S => ((U⁻¹:ℝ):ℂ) • inverseD S (A S)

def penalty (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :=
  LinearMap.toContinuousLinearMap ((U:ℂ) • D d L)

lemma SupportedFamily.difference (ha : SupportedFamily A) (hb : SupportedFamily B) :
    SupportedFamily (A-B) := by
  intro S
  refine ⟨(ha S).1.sub (hb S).1,?_⟩
  intro hn
  by_cases hz : A S = 0
  · exact (hb S).2 fun h => hn (by simp [hz,h])
  · exact (ha S).2 hz

lemma SupportedFamily.diagonal (ha : SupportedFamily A) : SupportedFamily (diag A) :=
  fun S => ⟨(ha S).1.pinch,fun hn => (ha S).2 fun h => hn (by simp [diag_apply,h,pinchDoublons])⟩

lemma SupportedFamily.off (ha : SupportedFamily A) : SupportedFamily (high A) :=
  ha.difference ha.diagonal

lemma SupportedFamily.generate (ha : SupportedFamily A) (U : ℝ) :
    SupportedFamily (generator U A) :=
  fun S => ⟨.smul _ (ha S).1.inverse,fun hn => (ha S).2 fun h => hn
    (by simp [generator,h,inverseD_zero])⟩

lemma generator_eq (A : Family d L) (U : ℝ) :
    generator U (high A) = generator U A := by
  funext S
  simp only [generator,high,Pi.sub_apply,diag_apply,inverseD_sub,inverseD_pinchDoublons,sub_zero]

lemma generator_skew (hA : Hermitian A) (S : SetOfSites d L) :
    LinearMap.adjoint (generator U A S) = -generator U A S := by
  rw [generator,← LinearMap.star_eq_adjoint,star_smul,RCLike.star_def,Complex.conj_ofReal,
    LinearMap.star_eq_adjoint,adjoint_inverseD S (hA S),smul_neg]

lemma generator_covariant (ha : Covariant A) (U : ℝ) : Covariant (generator U A) :=
  fun t u hg S => (covariant_inverseD ha t u hg S).smul _

lemma generator_weight (A : Family d L) (hu : 0 < U) (κ : ℝ) :
    weight κ (generator U A) ≤ 2/U * weight κ (high A) := by
  rw [← generator_eq A U]
  refine Finset.sup'_le _ _ fun x _ =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (weight_at le_rfl x) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · have he : onorm (d := d) (generator U (high A) S) =
        U⁻¹ * onorm (d := d) (inverseD S (high A S)) := by
      rw [generator,onorm,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      rfl
    rw [he,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (inverseD_bound S (high A S))
      (show 0 ≤ Real.exp (κ*S.card) * U⁻¹ by positivity)]
  · simp

lemma generator_term (hu : 0 < U) (ha : Local A) (S : SetOfSites d L) :
    generator U A S * ((U:ℂ) • D d L) - ((U:ℂ) • D d L) * generator U A S =
      -(high A S) := by
  have h : ((U⁻¹:ℝ):ℂ) * U = 1 := by push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hu.ne')
  rw [generator,smul_mul_smul_comm,smul_mul_smul_comm,h,mul_comm (U:ℂ),h,
    one_smul,one_smul,← neg_sub,D_comm_inverseD (ha S).2.1]
  rfl

lemma generator_ad (hu : 0 < U) (ha : Local A) :
    AdSeries.ad (clTotal (generator U A)) (penalty d L U) = -clTotal (high A) := by
  rw [AdSeries.ad_apply,clTotal,penalty,← toCLM_mul,← toCLM_mul,← map_sub,clTotal,
    ← map_neg,total,total,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact congrArg LinearMap.toContinuousLinearMap (Finset.sum_congr rfl fun S _ => generator_term hu ha S)

lemma hopping_split (d : Dim) (L : ℕ) [NeZero L] :
    high (hops : Family d L) = plus + minus := by
  funext S
  rw [high,Pi.sub_apply,diag_apply,pinchDoublons_hops,← D_comm_plus_sub_minus,
    mul_sub,sub_mul,sub_sub_sub_comm,Pi.add_apply]
  have h1 := plus_grade (d := d) (L := L) S
  have h2 := minus_grade (d := d) (L := L) S
  rw [Grade,one_smul] at h1
  rw [Grade,neg_one_smul] at h2
  rw [h1,h2,sub_neg_eq_add]

def stepTerm (U : ℝ) (A : Family d L) (k : ℕ) :=
  corrTerm (generator U A) A (high A) k

theorem step_series (hu : 0 < U) (ha : SupportedFamily A) :
    HasSum (fun k => clTotal (stepTerm U A k))
      (exp (clTotal (generator U A)) * (penalty d L U + clTotal A) *
        exp (-clTotal (generator U A)) - penalty d L U) :=
  corrected_series (ha.generate U) ha ha.off _ (generator_ad hu ha.locality)

theorem first_two (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    diag (stepTerm U (hops : Family d L) 0 + stepTerm U (hops : Family d L) 1) =
      second d L U := by
  have he : generator U (hops : Family d L) = first d L U := (first_eq_smul_inverseD_hops U).symm
  have hv : (hops : Family d L) = vZeroTerm + (plus + minus) := by
    rw [← hopping_split,high,show diag (hops : Family d L) = vZeroTerm from funext pinchDoublons_hops]
    abel
  simp only [stepTerm,he,hopping_split]
  rw [hv]
  exact first_diagonal U

end BeforeCut

end FixedU
