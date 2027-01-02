-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegionalTerms
public import ExactHubbard.Translated
public import FixedU.InverseCalc
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L] {t : V d L} {g : Occupation d L → ℝ}

lemma carry_empty (hg : shiftSigns (d := d) t g) (x : V d L) :
    Transports (shiftO (d := d) t) g (emptyOp x) (emptyOp (t+x)) :=
  ((Transports.one _ _).sub (transport_bilinear hg (x,0) (x,0))).mul
    ((Transports.one _ _).sub (transport_bilinear hg (x,1) (x,1)))

lemma carry_double (hg : shiftSigns (d := d) t g) (x : V d L) :
    Transports (shiftO (d := d) t) g (doubleOp x) (doubleOp (t+x)) :=
  (transport_bilinear hg (x,0) (x,0)).mul (transport_bilinear hg (x,1) (x,1))

lemma carry_pinch {A A' : Op d L} (S : SetOfSites d L)
    (h : Transports (shiftO (d := d) t) g A A') :
    Transports (shiftO (d := d) t) g (pinchDoublons S A)
      (pinchDoublons (shiftS (d := d) t S) A') := by
  unfold pinchDoublons
  rw [show (shiftS (d := d) t S).card = S.card from Finset.card_map _]
  exact Transports.sumOn _ _ _ fun k => ((transport_localDoublonProj t g S k).mul h).mul
    (transport_localDoublonProj t g S k)

lemma carry_hop (hg : shiftSigns (d := d) t g) (x y : V d L) :
    Transports (shiftO (d := d) t) g (bondHopD x y) (bondHopD (t+x) (t+y)) := by
  have he : shiftS (d := d) t {x,y} = {t+x,t+y} := by
    change Finset.map (Equiv.addLeft t).toEmbedding {x,y} = _
    simp [add_left_app]
  unfold bondHopD
  rw [← he]
  apply carry_pinch
  rw [← zero_sub,← zero_sub (∑ σ : Fin 2, (create (t+x,σ) * annihilate (t+y,σ) +
    create (t+y,σ) * annihilate (t+x,σ)))]
  exact (Transports.zero _ _).sub (Transports.sumOn _ _ _ fun σ =>
    (transport_bilinear hg (x,σ) (y,σ)).add (transport_bilinear hg (y,σ) (x,σ)))

lemma carry_bond (hg : shiftSigns (d := d) t g) (U : ℝ) (x y : V d L) :
    Transports (shiftO (d := d) t) g (bondEnergy U x y) (bondEnergy U (t+x) (t+y)) :=
  (((carry_hop hg x y).add (carry_empty hg x)).add (carry_empty hg y)).sub
    ((translate_singlet hg x y).smul _)

end ExactHubbard.Join
