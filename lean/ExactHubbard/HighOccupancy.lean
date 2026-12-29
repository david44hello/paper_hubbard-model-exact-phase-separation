-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HighTrial
public import ExactHubbard.AveragedDefect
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

open FixedU.Marginal Join Restore
variable {d : Dim} {L n : ℕ} [NeZero L] {U C₀ a₀ p m ε B ξ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ}
open RefCells

theorem numbered_vacancy (hL : 4 ≤ L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    occupation d Finset.univ (amplitudes g (numbered r).ψ) = f.avg (localVacancies Finset.univ) := by
  have h := torus_reprice hL hp hr hg 0 1
  unfold surfaceEnergy at h
  linarith only [h]

theorem translated_density (ht : IsEvenTorusSize L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (ensemble g hu (numbered r) t)) =
      vol d (polaronR d U) Y * vacancyDensity U f := by
  let s := numbered r
  let F := fun t => amplitudes g (s.shift hu t).ψ
  change (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (F t)) = _
  have hc : ∀ t, occupation d Y (F t) = ∑ i, occupation d Y ((s.shift hu t).waves g i) :=
    fun t => (occupation_register Y (F t)).symm
  have hb : (∑ i, occupation d Finset.univ (s.waves g i)) = f.avg (localVacancies Finset.univ) :=
    (occupation_register Finset.univ (amplitudes g s.ψ)).trans
      (numbered_vacancy ht.1 hp hr hg)
  have hm (i) : (Outside.unifSiteLaw d L).mean (fun t => occupation d Y ((s.shift hu t).waves g i)) =
      Y.card / (torusSites d L:ℝ) * occupation d Finset.univ (s.waves g i) :=
    Spin.mean_occupation hg hu (s.projected i) Y
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hp) _)
  have he := Spin.fraction_vol Y (polaronR d U)
  rw [GlueAverage.vol_univ] at he
  simp_rw [hc,Law.mean_sum,hm]
  rw [← Finset.mul_sum,hb,← he,mul_assoc,vacancyDensity]
  exact congrArg (fun y : ℝ => (Y.card:ℝ) / torusSites d L * y)
    (mul_div_cancel₀ (f.avg (localVacancies Finset.univ)) hv.ne').symm

theorem shifted_occupation (ht : IsEvenTorusSize L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (t : V d L) :
    occupation d Finset.univ (ensemble g hu (numbered r) t) = f.avg (localVacancies Finset.univ) := by
  rw [← numbered_vacancy ht.1 hp hr hg]
  unfold ensemble Recorded.shift
  rw [count_measured hg,pull_count,count_measured hg]

open Leaf
lemma reference_interval (hA : AllowedAt Z L U C₀ B ε m)
    (hl : Lowest Z U a₀ m L p) (hξ : ξ ≤ 1)
    {h : ℕ} {b : ℝ} (hb : 2 * exchangeJ U ≤ 8*b*rhoStarConst d)
    (hh : h ≤ torusSites d L) (hh₀ : (h:ℝ) ≤ upper d b * volume d U L)
    (hh₁ : (1-9*b)*rhoStarConst d * volume d U L ≤ (h:ℝ))
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (he : (Pure (d := d) ψ hn).energy Z U a₀ m Finset.univ 0 ≤ (-p+ξ)*volume d U L) :
    let φ := Pure (d := d) ψ hn
    (1-9*b)*rhoStarConst d ≤ vacancyDensity U φ ∧
    φ.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L := by
  intro φ
  have hd : φ.avg (D d L) ≤ 2 * exchangeJ U * volume d U L :=
    doublon_ref hA hl hξ he
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hA.pos) _)
  have hd₀ : 0 ≤ φ.avg (D d L) := by
    rw [D,Join.avg_sum]
    exact Finset.sum_nonneg fun _ _ => avg_double _ _
  have hbal : φ.avg (localVacancies Finset.univ) = h + φ.avg (D d L) := by
    change (∑ _i : Fin 1, expect (E d L) ψ) = (h:ℝ) + ∑ _i : Fin 1, expect (D d L) ψ
    rw [Fin.sum_univ_one,Fin.sum_univ_one,balance hh hψ hn]
  unfold upper at hh₀
  rw [vacancyDensity,le_div_iff₀ hv]
  constructor <;> linarith only [hbal,hd₀,hh₁,hh₀,hd,mul_le_mul_of_nonneg_right hb hv.le]

end ExactHubbard.Coherent
