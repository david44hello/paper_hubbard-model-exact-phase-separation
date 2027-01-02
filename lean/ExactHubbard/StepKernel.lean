-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StepRecord
public import ExactHubbard.FillSign
public import ExactHubbard.Realization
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
variable {d : Dim} {L : ℕ} [NeZero L] {x : V d L}
    {n j : ℕ} {r : Recorded d L n} {r' : Recorded d L j} {f : Ensemble d L}
    (θ : ℝ) (col : V d L → Bool) (ζ η : TJConf (V d L))

lemma step_complex (W : Op d L) (hr : f.RecordedBy r) (hr' : (step x θ f).RecordedBy r') :
    ∑ i, ⟪r'.ψ i,W (r'.ψ i)⟫_ℂ =
      ∑ i, ∑ j, ⟪branch (d := d) x θ (r.ψ i) j,W (branch (d := d) x θ (r.ψ i) j)⟫_ℂ := by
  apply Complex.ext
  · simp only [Complex.re_sum]
    exact step_record θ W x hr hr'
  have hh := step_record θ (Complex.I • W) x hr hr'
  simp only [Join.read,expect,LinearMap.smul_apply,inner_smul_right,Complex.I_mul_re,
    Finset.sum_neg_distrib,neg_inj] at hh
  simp only [Complex.im_sum]
  exact hh

def pairEntry (g : TJConf (V d L) → ℝ) (ζ η : TJConf (V d L)) (v : Vec d L) :=
  ⟪LocalGauge.gauged g v ζ,LocalGauge.gauged g v η⟫_ℂ

lemma step_entry (g : TJConf (V d L) → ℝ)
    (hr : f.RecordedBy r) (hr' : (step x θ f).RecordedBy r') :
    ∑ i, pairEntry g ζ η (r'.ψ i) =
    ∑ i, ∑ j, pairEntry g ζ η (branch (d := d) x θ (r.ψ i) j) := by
  let W : Op d L := (innerₛₗ ℂ (EuclideanSpace.single (emb η) 1)).smulRight
    (EuclideanSpace.single (emb ζ) 1)
  have h (v : Vec d L) : pairEntry g ζ η v = ((g η:ℂ)*g ζ) * ⟪v,W v⟫_ℂ := by
    change _ = _ * ⟪v,⟪EuclideanSpace.single (emb η) 1,v⟫_ℂ • EuclideanSpace.single (emb ζ) 1⟫_ℂ
    rw [inner_smul_right,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      map_one,one_mul,one_mul]
    simp only [pairEntry,LocalGauge.gauged,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  simp only [h,← Finset.mul_sum,step_complex θ W hr hr']

def retainFactor {W : Type} (x : W) (θ : ℝ) (ζ : TJConf W) :=
  if ζ x = none then Real.cos θ else 1

lemma retained_entry (x : V d L) (ψ : Vec d L) (g : TJConf (V d L) → ℝ) :
    LocalGauge.gauged g (retain (d := d) x θ ψ) ζ =
      (retainFactor x θ ζ:ℂ) * LocalGauge.gauged g ψ ζ := by
  simp only [LocalGauge.gauged,retain,defect,PiLp.add_apply,PiLp.smul_apply,
    LinearMap.add_apply,smul_eq_mul,empty_apply (d := d),double_apply (d := d),mem_emb,retainFactor]
  cases hz : ζ x with
  | none => simp; ring
  | some i => fin_cases i <;> simp

lemma fill_entry (x : V d L) (ψ : Vec d L) :
    LocalGauge.gauged (standardGauge col) (fillUp x ψ) ζ =
      if ζ x = some 0 then
        ((colourSign col x * (-1:ℝ)^(holes ζ).card:ℝ):ℂ) *
          ((remSign (stdSign _) {x} ζ:ℂ) *
            LocalGauge.gauged (standardGauge col) ψ (unfillHoles {x} ζ)) else 0 := by
  rw [LocalGauge.gauged,fillUp_apply]
  by_cases h : ζ x = some 0
  · rw [ite_eq_left h,ite_eq_left (by simp [h]),← mul_assoc,← Complex.ofReal_mul,
      fill_gauge col h,LocalGauge.gauged,unfill_emb h]
    push_cast
    ring
  simp [h]

lemma no_down (x : V d L) (i : Fin n) (r : Recorded d L n) : removeDown x (r.ψ i) = 0 := by
  ext X
  rw [removeDown_apply]
  split
  · rename_i he
    rw [r.projected i _ (fun h => h x ⟨Finset.mem_insert_of_mem he.1,Finset.mem_insert_self _ _⟩),
      mul_zero]
    rfl
  rfl

end ExactHubbard.Coherent
