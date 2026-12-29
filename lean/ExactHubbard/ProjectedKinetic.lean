-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedGraph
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
variable {d : Dim} {L : ℕ} [NeZero L] {ψ : Vec d L} {g : TJConf (V d L) → ℝ}

lemma gauged_empty (hp : ψ ∈ projectedSpace (V d L)) (hg : ∀ η, g η * g η = 1)
    (x : V d L) :
    expect (emptyOp x) ψ = Exclusion.siteWt (LocalGauge.gauged g ψ) x := by
  rw [emptyOp_expect_eq,Exclusion.siteWt]
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) (fun η => ?_)
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  · simp [LocalGauge.gauged,vac_emb (d := d),mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq (g η),hg]

lemma graph_bonds (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (U : ℝ)
    (hp : ψ ∈ projectedSpace (V d L)) :
    graphSum (d := d) G (fun x y => expect (bondEnergy U x y) ψ) / 2 =
      expect (tJOp G (exchangeJ U)) ψ +
      graphSum (d := d) G (fun x _ => expect (emptyOp x) ψ) := by
  let H := fun x y : V d L => expect (directed (d := d) x y) ψ
  let E := fun x _ : V d L => expect (emptyOp x) ψ
  let P := fun x y : V d L => expect (singletOp x y) ψ
  have he (x y : V d L) : expect (bondEnergy U x y) ψ =
      H x y + H y x + E x y + E y x - exchangeJ U * P x y := by
    have h := unpinch hp x y
    simp only [H,E,P,bondEnergy,expect,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,inner_sub_right,inner_add_right,inner_smul_right,
      Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] at h ⊢
    linarith only [h]
  have hsum : graphSum (d := d) G (fun x y => expect (bondEnergy U x y) ψ) =
      graphSum (d := d) G H + graphSum (d := d) G (fun x y => H y x) +
      graphSum (d := d) G E + graphSum (d := d) G (fun x y => E y x) -
      exchangeJ U * graphSum (d := d) G P := by
    simp only [graphSum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      split <;> simp [he]
  rw [hsum,reverse_sum (d := d) G H,reverse_sum (d := d) G E,graph_tj G _ hp]
  unfold H E P
  ring

theorem graph_kinetic (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (U : ℝ)
    (hp : ψ ∈ projectedSpace (V d L)) (hg : IsVacancyGauge G g) :
    graphSum (d := d) G (fun x y => expect (bondEnergy U x y) ψ) / 2 =
      kin (stdSign _) G (LocalGauge.gauged g ψ) -
      exchangeJ U * qf (exchangeMat G) (LocalGauge.gauged g ψ) := by
  rw [graph_bonds G U hp,LocalGauge.expect_tJOp hg _ hp,DropletKinetic.qf_tjMat,
    ← kinetic_sos,Exclusion.degree_sum]
  simp only [graphSum,gauged_empty hp hg.sq_one]
  ring

end ExactHubbard.Coherent
