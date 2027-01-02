-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RecordedRemoval
public import ExactHubbard.MeasuredBound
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

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

omit [NeZero L] in
lemma gap_empty (A : Region d L) : Gap (d := d) A ∅ :=
  ⟨Finset.disjoint_empty_right _,by simp⟩

lemma grand_empty (R m : ℝ) (F : TJConf (V d L) → ℂ) :
    localGrand d R m ∅ F = 0 := by
  simp [localGrand,occupation,WeakExchange.kinetic,bonds,singlets]

lemma layer_subtract (hu : 0 < U) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (A : Region d L) (m : ℝ) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    let T := layerTest (d := d) U (exchangeDensity d.toNat) m
    localGrand d (polaronR d U) m A (LocalGauge.gauged g ψ) =
      expect (T Finset.univ) ψ - expect (T Aᶜ) ψ := by
  have hi := layer_local hu (gap_empty A) hp hg m
  have hj := layer_local hu (gap_empty (d := d) ∅) hp hg m
  simp only [Finset.union_empty,Finset.compl_empty,grand_empty] at hi hj
  dsimp only
  linarith only [hi,hj]

lemma layer_difference (A : Region d L) (f : Ensemble d L) (U a m : ℝ) :
    layerEnergy f U a m Finset.univ - layerEnergy f U a m Aᶜ =
      (∑ x ∈ A, ∑ y ∈ A, link f U x y) + a * regionVol (d := d) U A -
        m * f.avg (localVacancies A) := by
  have he := (gap_empty A).divide_links f U
  have hi : Restore.incident f U Finset.univ = ∑ x, ∑ y, link f U x y := by simp [Restore.incident]
  simp only [Finset.union_empty,Finset.sum_empty] at he
  have hc : ((Finset.univ : Region d L).card:ℝ) = A.card + (Aᶜ.card:ℝ) := by
    rw [Finset.card_univ,← Finset.card_add_card_compl A,Nat.cast_add]
  have hv := Finset.sum_add_sum_compl A (fun x => f.avg (emptyOp x))
  simp only [layerEnergy,hi,he,regionVol,hc,localVacancies,avg_sum]
  rw [← hv]
  ring

lemma inside_record (hu : 0 < U) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (r : Recorded d L n) (A : Region d L) (m : ℝ) :
    (∑ i, localGrand d (polaronR d U) m A (r.waves g i)) =
      (∑ x ∈ A, ∑ y ∈ A, link (projectedEnsemble r) U x y) +
      exchangeDensity d.toNat * regionVol (d := d) U A -
        m * (projectedEnsemble r).avg (localVacancies A) := by
  simp only [Recorded.waves,fun i => layer_subtract hu hg A m (r.projected i),Finset.sum_sub_distrib]
  refine Eq.trans ?_ (layer_difference A (projectedEnsemble r) U (exchangeDensity d.toNat) m)
  rw [← layer_avg,← layer_avg]
  rfl

theorem recorded_surface (hL : 4 ≤ L) (hu : 0 < U)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (r : Recorded d L n) (A : Region d L) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m A (projectedFamily r g) =
      (∑ x ∈ A, ∑ y ∈ A, link (projectedEnsemble r) U x y) +
      exchangeDensity d.toNat * regionVol (d := d) U A -
        m * (projectedEnsemble r).avg (localVacancies A) -
        exchangeDensity d.toNat / (2 * d.toReal) * (boundary d L A).card / (polaronR d U)^d.toNat := by
  rw [← surface_register A (projectedFamily r g)]
  change (∑ i, surfaceEnergy d (polaronR d U) m A (r.waves g i)) = _
  have hm (i : Fin n) : nsq (r.waves g i) = ‖r.ψ i‖^2 :=
    LocalGauge.nsq_gauged hg.sq_one (r.projected i)
  simp only [surface_local_eq d hL,hm,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    r.unit,mul_one,inside_record hu hg r A m]

lemma counted_surface (A : Region d L) (R m : ℝ) :
    surfaceEnergy d R m A (byNumber F) = surfaceEnergy d R m A F := by
  have hs : singlets d A (byNumber F) = singlets d A F := by
    unfold singlets
    congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    by_cases h : holes x = holes y
    · rw [euclid_inner_real_eq_re,byNumber_inner,ite_eq_left (congrArg Finset.card h),
        euclid_inner_real_eq_re]
    rw [Reading.singletMat_eq_zero_of_holes_ne _ _ h,zero_mul,zero_mul]
  simp only [surfaceEnergy,hs,WeakExchange.kinetic,occupation,byNumber_norm,byNumber_ordCost,byNumber_nsq]

lemma records_surface (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hL : 4 ≤ L) (hu : 0 < U) (h : Records g f F) (hr : f.RecordedBy r)
    (A : Region d L) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m A F =
      (∑ x ∈ A, ∑ y ∈ A, link (projectedEnsemble r) U x y) +
      exchangeDensity d.toNat * regionVol (d := d) U A -
        m * f.avg (localVacancies A) -
        exchangeDensity d.toNat / (2 * d.toReal) * (boundary d L A).card / (polaronR d U)^d.toNat := by
  obtain ⟨n',v,hv,hh⟩ := h
  have he : SameReducedState A F (byNumber (projectedFamily v g)) := by
    funext x y
    simp only [reducedDensity,euclid_inner_real_eq_re,hh]
  have hsame (W : Op d L) : (projectedEnsemble v).avg W = (projectedEnsemble r).avg W :=
    (recorded_mean hv W).trans (recorded_mean hr W).symm
  rw [he.surfaceEnergy_eq _ _ (Finset.Subset.refl A),counted_surface,recorded_surface hL hu hg]
  simp only [link,hsame,localVacancies,avg_sum,vacancy_eq hr]

end ExactHubbard.Coherent
