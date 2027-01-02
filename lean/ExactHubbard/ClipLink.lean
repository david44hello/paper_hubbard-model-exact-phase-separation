-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BondCorrection
public import ExactHubbard.ClippedTrial
public import ExactHubbard.InsideEnergy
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

lemma clip_factor (A S : Region d L) (R : ℝ) (x : V d L) :
    Join.factor (thetaS d R S A) (lostSites d R S A).toList x =
      Real.cos (thetaS d R S A x) := by
  simp only [Join.factor,Finset.mem_toList]
  split
  · rfl
  rename_i hn
  rw [thetaS_eq_zero_of_notMem_lostSites d R S A hn,Real.cos_zero]

lemma clip_hop (A S : Region d L) (R : ℝ) (f : Ensemble d L) {x y : V d L} (hx : x ≠ y) :
    (clip R S A f).avg (bondHopD x y) =
      Real.cos (thetaS d R S A x) * Real.cos (thetaS d R S A y) * f.avg (bondHopD x y) := by
  rw [clip,run_hop _ _ hx _ (Finset.nodup_toList _),clip_factor,clip_factor]

lemma clip_link_off (A S : Region d L) (R U : ℝ) (f : Ensemble d L) {x y : V d L}
    (he : ¬(x ∈ lostSites d R S A ∨ y ∈ lostSites d R S A)) :
    link (clip R S A f) U x y = link f U x y := by
  have hxy : ∀ z ∈ (lostSites d R S A).toList, z ∉ ({x,y} : SetOfSites d L) := by
    simp only [Finset.mem_toList,Finset.mem_insert,Finset.mem_singleton]
    rintro z hz (rfl|rfl) <;> tauto
  have ha : OutsideCommute {x,y} (bondEnergy (d := d) U x y) := (local_bond x y U).outside
  rw [link,link,clip,run_outside _ _ _ ha hxy]

set_option maxHeartbeats 800000 in
lemma clip_link (hu : 4 ≤ U) (hr : 1 ≤ polaronR d U)
    {x y : V d L} (hx : x ∈ A) (hy : y ∈ A) (h : (torusGraph d.toNat L).Adj x y)
    (S : Region d L) (hf : f.RecordedBy r) :
    let R := polaronR d U
    link (clip R S A f) U x y - link (clip R S A (projectedEnsemble r)) U x y ≤
    link f U x y - link (projectedEnsemble r) U x y +
      (bondDebit R S A f x + bondDebit R S A f y) := by
  intro R
  by_cases he : x ∈ lostSites d R S A ∨ y ∈ lostSites d R S A
  case neg =>
    rw [clip_link_off _ _ _ _ _ he,clip_link_off _ _ _ _ _ he]
    exact le_add_of_nonneg_right (add_nonneg (debit_nonneg hr _ _ _ _) (debit_nonneg hr _ _ _ _))
  let θ := thetaS d R S A
  let c := Real.cos (θ x) * Real.cos (θ y)
  let p := projectedEnsemble r
  have hc : c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (theta_cos _ _ _ _) (theta_cos _ _ _ _),
      (mul_le_of_le_one_left (theta_cos _ _ _ _) (Real.cos_le_one _)).trans (Real.cos_le_one _)⟩
  have hu' : 0 < U := by linarith
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hd : p.avg (bondHopD x y) - exchangeJ U * p.avg (singletOp x y) ≤
      f.avg (bondHopD x y) - exchangeJ U * f.avg (singletOp x y) +
        136 * (f.avg (doubleOp x) + f.avg (doubleOp y)) := by
    have h₁ := bond_ensemble hf hu x y
    simp only [bondEnergy,avg_sub,avg_add,avg_real,vacancy_eq hf] at h₁
    unfold p
    linarith only [h₁]
  have ht := product_loss (sq_nonneg R) hJ.le hc (bounded_spin f x y) (bounded_spin p x y)
    (bounded_spin (clip R S A f) x y) (bounded_spin (clip R S A p) x y) hd
  have hs := step_angles hx hy h hr S f
  have hs' := step_angles hy hx h.symm hr S f
  dsimp only at hs hs'
  rw [mul_comm (Real.cos (thetaS d R S A y))] at hs'
  have hj : R^2 * exchangeJ U = 1 / R^d.toNat := by
    simpa only [mul_one] using scaled_volume d hu' 1
  have hz : (0:ℝ) ≤ 1/R^d.toNat := by have : 1 ≤ R := hr; positivity
  have hdebit := debit_two hr S A f x y he
  have hv (z : V d L) : (clip R S A p).avg (emptyOp z) = (clip R S A f).avg (emptyOp z) := by
    rw [clip,clip,run_empty _ _ _ _ (Finset.nodup_toList _),run_empty _ f _ _ (Finset.nodup_toList _)]
    rw [vacancy_eq hf]
  change link (clip R S A f) U x y - link (clip R S A p) U x y ≤
    link f U x y - link p U x y + _
  rw [link_eq _ _ h,link_eq _ _ h,link_eq _ _ h,link_eq _ _ h,
    clip_hop _ _ _ _ h.ne,clip_hop _ _ _ _ h.ne,hv,hv]
  unfold c θ at ht
  dsimp only [savedD] at hdebit
  unfold p R at *
  rw [vacancy_eq hf,vacancy_eq hf]
  linarith only [hs,hs',ht,hdebit,hj,hz]

end ExactHubbard.Coherent
