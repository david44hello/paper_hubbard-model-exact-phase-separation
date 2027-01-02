-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedKinetic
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

variable {d : Dim} {L : ℕ} [NeZero L]
    {g : TJConf (V d L) → ℝ} {ψ : Vec d L}

/-- Keep the full vertex set, retaining only edges incident on the layer. -/
def touching (d : Dim) {L : ℕ} [NeZero L] (A : SetOfSites d L) : SimpleGraph (V d L) where
  Adj x y := (x ∈ A ∨ y ∈ A) ∧ (torusGraph d.toNat L).Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

instance touching_adj (A : SetOfSites d L) : DecidableRel (touching d A).Adj := by
  unfold touching; dsimp; infer_instance

lemma touch_gauge (A : SetOfSites d L) (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    IsVacancyGauge (touching d A) g :=
  ⟨hg.sq_one,fun x y η σ h => hg.hop x y η σ h.2,fun x y η σ τ h => hg.exchange x y η σ τ h.2⟩

lemma occupation_gauge (S : SetOfSites d L) (hp : ψ ∈ projectedSpace (V d L))
    (hg : ∀ η, g η * g η = 1) :
    expect (localVacancies S) ψ = occupation d S (LocalGauge.gauged g ψ) := by
  rw [localVacancies,FixedU.Spin.expect_sum]
  simp_rw [fun x => gauged_empty hp hg x,Exclusion.siteWt]
  rw [Finset.sum_comm,occupation]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  congr 3
  ext x
  simp [and_comm]

lemma layer_formula (U a μ : ℝ) (A : SetOfSites d L) (ψ : Vec d L) :
    expect (layerTest (d := d) U a μ A) ψ =
      polaronR d U^2 * (graphSum (d := d) (touching d A)
        (fun x y => expect (bondEnergy U x y) ψ) / 2) +
      a * regionVol (d := d) U A * ‖ψ‖^2 - μ * expect (localVacancies A) ψ := by
  have hr (B : Op d L) (r : ℝ) :
      expect ((r:ℂ) • B) ψ = r * expect B ψ := by
    rw [expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul];rfl
  have hs (B C : Op d L) : expect (B-C) ψ = expect B ψ - expect C ψ := by
    simp [expect,inner_sub_right]
  rw [layerTest,hs,FixedU.Spin.expect_add,hr,hr,expect_one (d := d)]
  congr 2
  simp only [FixedU.Spin.expect_sum,graphSum,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have he : (touching d A).Adj x y ↔ (x ∈ A ∨ y ∈ A) ∧ (torusGraph d.toNat L).Adj x y := Iff.rfl
  simp only [he]
  have hz : expect (0 : Op d L) ψ = 0 := by simp [expect]
  by_cases h : x ∈ A ∨ y ∈ A
  · by_cases ha : (torusGraph d.toNat L).Adj x y
    · simp only [h,ha,ite_true,true_and,hr]; ring
    simp [ha,hz]
  simp [h,hz]

theorem layer_kinetic (U a μ : ℝ) (A : SetOfSites d L)
    (hp : ψ ∈ projectedSpace (V d L)) (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    let F := LocalGauge.gauged g ψ
    expect (layerTest (d := d) U a μ A) ψ =
      polaronR d U^2 * (kin (stdSign _) (touching d A) F -
        exchangeJ U * qf (exchangeMat (touching d A)) F) +
      a * regionVol (d := d) U A * ‖ψ‖^2 - μ * occupation d A F := by
  rw [layer_formula,graph_kinetic _ _ hp (touch_gauge A hg),occupation_gauge A hp hg.sq_one]

end ExactHubbard.Coherent
