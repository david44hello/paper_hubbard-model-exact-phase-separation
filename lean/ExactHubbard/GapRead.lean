-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EmptyInterior
public import ExactHubbard.RegisterReduction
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

open Join Restore Leaf WeakExchange.Outside
variable {d : Dim} {L n : ℕ} [NeZero L] {I B : Region d L} {R m U : ℝ}
    {F : CWave d L} {g : TJConf (V d L) → ℝ}
variable {f : Ensemble d L} {r : Recorded d L n}

lemma vacancy_register (hr : f.RecordedBy r) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (x : V d L) :
    (∑ i, Exclusion.siteWt ((numbered r).waves g i) x) = f.avg (emptyOp x) := by
  have hd (a) : ‖projectedFamily (numbered r) g a‖^2 = ‖projectedFamily r g a‖^2 := by
    rw [← real_inner_self_eq_norm_sq,euclid_inner_real_eq_re,numbered_gram,
      ← euclid_inner_real_eq_re,real_inner_self_eq_norm_sq,byNumber_norm]
  have he (a) : (∑ i, ‖(numbered r).waves g i a‖^2) = ∑ i, ‖r.waves g i a‖^2 := by
    simpa only [PiLp.norm_sq_eq_of_L2,projectedFamily,WithLp.ofLp_toLp] using hd a
  rw [← vacancy_eq hr]
  refine Eq.trans (b := ∑ i, Exclusion.siteWt (r.waves g i) x) ?_ ?_
  · unfold Exclusion.siteWt
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hx : a x = none <;> simp only [hx,ite_true,ite_false,he,Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun i _ => (gauged_empty (r.projected i) hg.sq_one x).symm

lemma grand_register (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (A : Region d L) (m : ℝ) :
    (∑ i, localGrand d (polaronR d U) m A ((numbered r).waves g i)) =
      ∑ i, localGrand d (polaronR d U) m A (r.waves g i) := by
  have h₁ := records_surface hg hL hU (numbered_records hr g) hr A m
  have h₂ := recorded_surface hL hU hg r A m
  have h₃ (k : ℕ) (P : Recorded d L k) :
      surfaceEnergy d (polaronR d U) m A (projectedFamily P g) =
        (∑ i, localGrand d (polaronR d U) m A (P.waves g i)) -
        exchangeDensity d.toNat / (2*d.toReal) * (boundary d L A).card / (polaronR d U)^d.toNat := by
    rw [← surface_register A (projectedFamily P g)]
    change (∑ i, surfaceEnergy d _ _ _ (P.waves g i)) = _
    have hm (i) : nsq (P.waves g i) = ‖P.ψ i‖^2 :=
      LocalGauge.nsq_gauged hg.sq_one (P.projected i)
    simp only [surface_local_eq d hL,hm,Finset.sum_sub_distrib,← Finset.sum_div,
      ← Finset.mul_sum,P.unit,mul_one]
  rw [h₃] at h₁ h₂
  simp only [localVacancies,avg_sum,vacancy_eq hr] at h₂ h₁
  exact sub_left_inj.mp (h₁.trans h₂.symm)

theorem projected_active (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (h : Gap (d := d) I B)
    (hc : ∀ x ∈ B, f.avg (emptyOp x) = 0) (m : ℝ) :
    (∑ i, Flex.activeExterior d (polaronR d U) m Iᶜ Bᶜ ((numbered r).waves g i)) ≤
      projectedEnergy r U (exchangeDensity d.toNat) m (I ∪ B)ᶜ +
      (boundary d L (I ∪ B)).card / (polaronR d U)^d.toNat := by
  have hw (i) (x) (hx : x ∈ B) : Exclusion.siteWt ((numbered r).waves g i) x = 0 := by
    have he := (vacancy_register hr hg x).trans (hc x hx)
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp he i (Finset.mem_univ i)
    exact fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    masked_exterior h (polaronR_pos d hU) (hw i) m
  have hn (i) : nsq ((numbered r).waves g i) = ‖(numbered r).ψ i‖^2 :=
    LocalGauge.nsq_gauged hg.sq_one ((numbered r).projected i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hn,← Finset.mul_sum,
    (numbered r).unit,mul_one,grand_register hL hU hr hg] at hi
  let T := layerTest (d := d) U (exchangeDensity d.toNat) m (I ∪ B)ᶜ
  have he : (projectedEnsemble r).avg T = projectedEnergy r U (exchangeDensity d.toNat) m (I ∪ B)ᶜ := by
    unfold T
    rw [layer_avg,projectedEnergy,atom_layer _ _ _ _ (fun x _ => projected_D r x)]
    unfold layerEnergy
    ring
  refine hi.trans_eq (congrArg (· + _) ?_)
  rw [← he,Ensemble.avg]
  simp only [T,projectedEnsemble,fun i => layer_local hU h (r.projected i) hg m,
    Finset.sum_sub_distrib,Recorded.waves]
  rfl

end ExactHubbard.Coherent
