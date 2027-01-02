-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.IncidentBonds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join
variable {L n : ℕ} [NeZero L] {r : Recorded d L n} {f : Ensemble d L}
  {U : ℝ} {A N : SetOfSites d L}

lemma bond_before {U : ℝ} (hu : 4 ≤ U) (x y : V d L) (ψ : Vec d L) :
    expect (bondEnergy U x y) ψ ≤
      (∑ D, expect (bondEnergy U x y) (Ensemble.eraseBranch (d := d) ψ D)) + 136 * (expect (doubleOp x) ψ + expect (doubleOp y) ψ) := by
  let T : SetOfSites d L := {x,y}
  let A : Op d L := bondHopD (d := d) x y - (exchangeJ U:ℂ) • singletOp x y
  have ho : OutsideCommute T A :=
    (outsideCommute_bondHopD x y).sub ((Remove.outside_pair x y).smul _)
  have hp : Commute A (localDoublonProj (d := d) T 0) :=
    ((commute_localDoublons_iff _ _).mp (commute_localDoublons_bondHopD x y) 0).sub_left
      ((Remove.fixed_projector x y T).smul_left _)
  have hn : onorm (d := d) A ≤ 17 := by
    have hj : 0 < exchangeJ U := by unfold exchangeJ; exact div_pos (by norm_num) (by linarith)
    have hj' : exchangeJ U ≤ 1 := (div_le_one (by linarith : 0 < U)).mpr hu
    have hh := onorm_bondHopD_le x y
    have hs := Pair.singlet_size x y
    unfold A
    unfold onorm at hh hs ⊢
    rw [map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj]
    linarith only [hh,mul_le_of_le_one_left
      (norm_nonneg (LinearMap.toContinuousLinearMap (singletOp x y))) hj',hs]
  have hT : (T.card:ℝ) ≤ 2 := by exact_mod_cast (show T.card ≤ 2 from Finset.card_le_two)
  have hD : ∑ z ∈ T, expect (doubleOp z) ψ ≤ expect (doubleOp x) ψ + expect (doubleOp y) ψ := by
    by_cases he : x = y
    · subst y; simp [T,doubleOp_expect_nonneg]
    · simp [T,he]
  have hc := recorded_cost ho.neg hp.neg_left ψ
  have hn' : onorm (d := d) (-A) = onorm (d := d) A := by
    rw [onorm,onorm,map_neg,norm_neg]
  have he' (v : Vec d L) : expect (-A) v = -expect A v := by
    simp [expect,inner_neg_right]
  simp only [hn',he',Finset.sum_neg_distrib] at hc
  have hb : T.card * (4 * onorm (d := d) A * ∑ z ∈ T, expect (doubleOp z) ψ) ≤
      136 * (expect (doubleOp x) ψ + expect (doubleOp y) ψ) := by
    have hpos := onorm_nonneg A
    have hs : 0 ≤ ∑ z ∈ T, expect (doubleOp z) ψ :=
      Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _
    rw [show (136:ℝ) = 2*(4*17) by norm_num,mul_assoc 2 (4*17)]
    gcongr
  have hv (z : V d L) : ∑ D, expect (emptyOp z) (Ensemble.eraseBranch (d := d) ψ D) =
      expect (emptyOp z) ψ := by
    rw [← mean_inside ψ (Remove.outside_empty z) (Finset.Subset.refl _),vacancies]
  have heq (φ : Vec d L) : expect (bondEnergy U x y) φ =
      expect A φ + expect (emptyOp x) φ + expect (emptyOp y) φ := by
    simp only [bondEnergy,A,expect,LinearMap.add_apply,LinearMap.sub_apply,inner_add_right,
      inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  simp_rw [heq,Finset.sum_add_distrib,hv]
  linarith only [hc,hb]

lemma before_avg (h : f.RecordedBy r) (hu : 4 ≤ U) (x y : V d L) :
    f.avg (bondEnergy U x y) ≤ (projectedEnsemble r).avg (bondEnergy U x y) +
      136 * (f.avg (doubleOp x) + f.avg (doubleOp y)) := by
  change _ ≤ (∑ i, expect (bondEnergy (d := d) U x y) (r.ψ i)) + _
  rw [recorded_mean h]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => bond_before hu x y (f.v i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hc
  exact hc

lemma incident_compare {g : Ensemble d L} (hl : 3 ≤ L)
    (w : V d L → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x y, (torusGraph d.toNat L).Adj x y → (x ∈ A ∨ y ∈ A) →
      link f U x y ≤ link g U x y + w x + w y) :
    incident f U A ≤ incident g U A + 4 * (d.toNat:ℝ) * ∑ x, w x := by
  refine le_trans ?_ (add_le_add_right (neighbor_both hl Finset.univ w hw) _)
  unfold incident
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases ha : (torusGraph d.toNat L).Adj x y
  · rw [ite_eq_left ha]
    by_cases hm : x ∈ A ∨ y ∈ A
    · rw [ite_eq_left hm,ite_eq_left hm,← add_assoc]
      exact h x y ha hm
    rw [ite_eq_right hm,ite_eq_right hm,zero_add]
    exact add_nonneg (hw x) (hw y)
  simp [link,ha]

theorem before_recording (hu : 4 ≤ U) (hl : 3 ≤ L) (h : f.RecordedBy r)
    (hs : expandTwo (d := d) A ⊆ N) :
    incident f U A ≤ incident (projectedEnsemble r) U A +
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) := by
  let t := polaronR d U ^ 2 / 2 * 136
  have ht : 0 ≤ t := by unfold t; positivity
  let w (x : V d L) := t * localD f N x
  have hw (x) : 0 ≤ w x := mul_nonneg ht (D_nonneg f N x)
  have he : 4 * (d.toNat:ℝ) * ∑ x, w x =
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) := by
    unfold w
    rw [← Finset.mul_sum,D_total]; unfold t; ring
  rw [← he]
  apply incident_compare hl w hw
  intro x y ha hm
  obtain ⟨hx,hy⟩ := hm.elim (fun hx => adjacent_inside hs hx ha)
    (fun hy => (adjacent_inside hs hy ha.symm).symm)
  simp only [link,ha,ite_true,w,localD,hx,hy,t]
  linarith only [mul_le_mul_of_nonneg_left (before_avg h hu x y)
    (sq_nonneg (polaronR d U))]

end ExactHubbard.Restore
