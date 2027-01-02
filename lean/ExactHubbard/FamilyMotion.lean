-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftPhase
public import FixedU.FlexTranslate
public import ExactHubbard.TorusTranslation
public import ExactHubbard.RegisterReduction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface TorusBox
open GlueAverage
open GlueAverage.Defect (tr move rel rel_sq rel_line sg sg_sq sg_eq)

variable {L h : ℕ} [NeZero L]
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ} {ψ : Vec .d3 L}

def motion (g : TJConf (V .d3 L) → ℝ) (u : V .d3 L → Occupation .d3 L → ℝ)
    (ψ : Vec .d3 L) (t : V .d3 L) : CWave .d3 L :=
  LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := .d3) t) (u t) ψ)

lemma motion_eq (ht : IsEvenTorusSize L) (hp : ∀ η, (holes η).card ≠ h → LocalGauge.gauged g ψ η = 0) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)) (t : Sites .d3 L) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ η,
      motion g u ψ t η = ((c * sg t (holes η) : ℝ):ℂ) *
        LocalGauge.gauged g ψ (pushConf (tr t) η) := by
  obtain ⟨c,hc,hsg⟩ := stable_sign (d := .d3) (L := L) (g := g) ht h hg (hu t)
  refine ⟨c,hc,?_⟩
  intro η
  have he : pushConf (tr t) η = Spin.moveCfg (d := .d3) t η := by
    funext y
    obtain ⟨x,rfl⟩ := (tr t).surjective y
    exact (pushConf_apply (tr t) η x).trans (Spin.move_apply η x).symm
  rw [motion,Spin.move_gauged (d := .d3) (L := L) (g := g) hg,he]
  by_cases ha : (holes η).card = h
  · rw [hsg η ha,sg_eq]
  have hz := hp (Spin.moveCfg (d := .d3) t η)
    (by rw [← he,holes_pushConf,Finset.card_map]; exact ha)
  rw [hz,mul_zero,mul_zero]

theorem motion_covariant (ht : IsEvenTorusSize L) (hp : ∀ η, (holes η).card ≠ h → LocalGauge.gauged g ψ η = 0) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)) (t r : Sites .d3 L) :
    Nonempty (Flex.WaveMove r (motion g u ψ (t+r)) (motion g u ψ t)) := by
  obtain ⟨a,ha,hta⟩ := motion_eq ht hp hg hu (t+r)
  obtain ⟨b,hb,htb⟩ := motion_eq ht hp hg hu t
  refine ⟨⟨fun X => a*b*rel t r X,?_,?_,?_⟩⟩
  · intro η
    have he : pushConf (tr t) (pushConf (tr r) η) = pushConf (tr (t+r)) η := by
      funext y
      obtain ⟨x,rfl⟩ := (tr (t+r)).surjective y
      rw [pushConf_apply]
      change pushConf (tr t) (pushConf (tr r) η) (t+r+x) = _
      rw [add_assoc]
      exact (pushConf_apply (tr t) _ (r+x)).trans (pushConf_apply (tr r) _ x)
    rw [hta,htb,he,holes_pushConf,← mul_assoc,← Complex.ofReal_mul]
    refine congrArg (fun y : ℝ => (y:ℂ) * LocalGauge.gauged g ψ (pushConf (tr (t+r)) η)) ?_
    change _ = a*b*rel t r (holes η) * (b * sg t (move r (holes η)))
    unfold rel
    rw [show ∀ x y : ℝ, a*b*(x*y)*(b*y) = a*x*(b^2*y^2) from fun x y => by ring,
      hb,sg_sq,one_mul,mul_one]
  · intro X
    rw [mul_pow,mul_pow,ha,hb,rel_sq,one_mul,one_mul]
  · intro Y x y hx hy
    rw [rel_line t r Y hx hy, mul_mul_mul_comm (a*b) _ (a*b), ← sq, mul_pow,ha,hb,one_mul,one_mul]

end ExactHubbard.Coherent
