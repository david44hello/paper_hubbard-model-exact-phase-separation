-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GraphSplit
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

open Restore Join
variable {d : Dim} {L : ℕ} [NeZero L] {I J : SetOfSites d L}
    {g : TJConf (V d L) → ℝ} {ψ : Vec d L} {U : ℝ}

/-- All bonds crossing either cut are included exactly once in the
difference of the three quadratic forms. -/
theorem layer_local (hu : 0 < U) (h : Gap (d := d) I J)
    (hp : ψ ∈ projectedSpace (V d L)) (hg : IsLocalGauge (torusGraph d.toNat L) g) (μ : ℝ) :
    let F := LocalGauge.gauged g ψ
    let R := polaronR d U
    expect (layerTest (d := d) U (exchangeDensity d.toNat) μ (I ∪ J)ᶜ) ψ =
      localGrand d R μ Finset.univ F - localGrand d R μ I F - localGrand d R μ J F := by
  intro F R
  have he : layer (d := d) I J = (I ∪ J)ᶜ := by ext; simp
  have ho := occupation_univ_eq_add_layer h.disjoint F
  rw [he] at ho
  have hk := kinetic_split h F
  have hs := singlet_split h F
  have hm : nsq F = ‖ψ‖^2 := LocalGauge.nsq_gauged hg.sq_one hp
  have hc : ((Finset.univ : SetOfSites d L).card:ℝ) =
      (I.card:ℝ) + J.card + ((I ∪ J)ᶜ: SetOfSites d L).card := by
    have hh := Finset.card_union_of_disjoint (show Disjoint (I ∪ J) (I ∪ J)ᶜ by
      exact Finset.disjoint_left.mpr fun _ hx hc => Finset.mem_compl.mp hc hx)
    rw [show (I ∪ J) ∪ (I ∪ J)ᶜ = Finset.univ by ext; simp; tauto,
      Finset.card_union_of_disjoint h.disjoint] at hh
    exact_mod_cast hh
  rw [layer_kinetic _ _ _ _ hp hg]
  dsimp only [localGrand]
  rw [ho,hk,hs,hm,hc]
  unfold R regionVol
  rw [mul_sub,← mul_assoc (polaronR d U ^ 2) (exchangeJ U),scaled_volume d hu]
  ring

lemma surface_charged (hL : 4 ≤ L) (hu : 0 < U) (A : SetOfSites d L)
    (μ : ℝ) (F : TJConf (V d L) → ℂ) :
    surfaceEnergy d (polaronR d U) μ A F ≤ localGrand d (polaronR d U) μ A F := by
  rw [surface_local_eq d hL]
  apply sub_le_self
  have := Sec1.exchangeDensity_pos d
  have hr := polaronR_pos d hu
  have hd := Sec1.dim_toReal_pos d
  have hn := nsq_nonneg F
  positivity

theorem layer_surface (hL : 4 ≤ L) (hu : 0 < U) (h : Gap (d := d) I J)
    (hp : ψ ∈ projectedSpace (V d L)) (hg : IsLocalGauge (torusGraph d.toNat L) g) (μ : ℝ) :
    let F := LocalGauge.gauged g ψ
    let R := polaronR d U
    expect (layerTest (d := d) U (exchangeDensity d.toNat) μ (I ∪ J)ᶜ) ψ ≤
      surfaceEnergy d R μ Finset.univ F - surfaceEnergy d R μ I F - surfaceEnergy d R μ J F := by
  intro F R
  have he : surfaceEnergy d R μ Finset.univ F = localGrand d R μ Finset.univ F := by
    rw [surface_local_eq d hL]
    simp [boundary]
  rw [he,layer_local hu h hp hg]
  exact sub_le_sub (sub_le_sub_left (surface_charged hL hu I μ F) _)
    (surface_charged hL hu J μ F)

end ExactHubbard.Coherent
