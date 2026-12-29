-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Grid
public import WeakExchange.ReadingMatchSurface
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement ReadingMatch

abbrev CWave (d : Dim) (L : ℕ) := TJConf (Sites d L) → ℂ

variable {d : Dim} {L q l m : ℕ} [NeZero L]
def Grid.complexAllowed (D : Grid d L q) (J b : ℝ) (M : ℕ) (u : Sites d L → Kind) (f : CWave d L) : Prop :=
  (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) ∧
  ∀ a ∈ corners d L q, ¬ (u a).rich →
    ∀ z ∈ corners d L q, near (d := d) q M a z → u z ≠ .unread

namespace Flex

def complexAmp (f : CWave d L) : Fin 1 → Amp (Sites d L) :=
  fun _ => WithLp.toLp 2 f

def complexBeta (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (f : CWave d L) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    let M := (partReadCells hp ϖ).setup hτ (complexAmp f)
    ∫ σ : M.FullLabel, M.fullWeight σ *
        K.rawBadCharge (2 * η) (M.fullPair σ) (M.fullOmega σ.1) (enlarged d L q a)
      ∂M.fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

end Flex
end WeakExchange
