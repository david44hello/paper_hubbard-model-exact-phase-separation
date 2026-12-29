-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnForm
import all SquareTJ.FixedShift2D
import all FixedU.Large31Form
import all FixedU.GainPad
import all FixedU.GainMesh
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.FixedShift2D

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open WeakExchange WeakExchange.Outside WeakExchange.TruncatedPair WeakExchange.FixedShift
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin MeasureTheory
open HubbardPlane (T2 sq2 chiP formXYAt torQAt torQbarAt cbar Flipped freeE dipE jumpSum weakSum
  markSum rawSize rawFree rawWeak kap0)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

variable {L l : ℕ} [NeZero L]

lemma bondForm_eq_formXY_2DAt (W : Window) (hα : W.α = turn)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (x y : Sites .d2 L) (v : Spinor) :
    p.bondForm W x y v = formXYAt W.δ (chiP (p.χ x)) (chiP (p.χ y)) v := by
  have hline : ∀ z, p.line z = chiP (p.χ z) := fun z => by
    simp only [Pair.line, hp, Finset.mem_univ, ite_true, chiP_eq_rankOneProj]
  have hα' : W.α = HubbardPlane.turn := by
    exact hα
  have hθ' : 1 - HubbardPlane.turn = HubbardPlane.transverse := by
    rfl
  have hsq : ∀ u : Spinor, HubbardTexture.sq2 u = sq2 u := fun _ => rfl
  unfold Pair.bondForm formXYAt
  simp only [true_and, hline, hα', hθ', hsq]
  split_ifs with h1 h2
  · exfalso; linarith
  · rfl
  · rfl
  · exfalso; linarith

variable {κ : Type} [Fintype κ]

lemma factor_shift_2DAt (W : Window) (hα : W.α = turn)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (R : ℝ)
    (β : κ → Sites .d2 L → ℂ) (a : Fin 2) (s : ℕ) :
    factorShifted (tensor2D p.χ β) Finset.univ R (p.bondForm W) a s =
      R ^ 2 * ∑ k, torQAt W.δ p.χ (fun x i => p.χ x i * β k x) a s := by
  unfold factorShifted torQAt
  simp only [Finset.mem_univ, ↓reduceIte, bondForm_eq_formXY_2DAt W hα p hp]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  unfold factorDelta tensor2D
  simp only [Matrix.of_apply]
  have hv : ∀ (u w : Spinor), u - w = (fun j => u j - w j) := fun _ _ => rfl
  simp only [hv]
  ring!

lemma factor_average_2DAt (W : Window) (hα : W.α = turn)
    (p : Pair .d2 L) (hp : p.Ω = Finset.univ) (R : ℝ) (β : κ → Sites .d2 L → ℂ) :
    factorQbar W R p (tensor2D p.χ β) Finset.univ =
      R ^ 2 * ∑ k, torQbarAt W.δ W.n W.s p.χ (fun x i => p.χ x i * β k x) := by
  unfold torQbarAt factorQbar
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := funext (factor_shift_2DAt W hα p hp R β a)
  rw [he, TruncatedPair.scaleAvg_const_mul]
  exact congrArg (R ^ 2 * ·) (HubbardPlane.scaleAvg_sum W.n W.s Finset.univ
    (fun k => torQAt W.δ p.χ (fun x i => p.χ x i * β k x) a))

end SquareTJ.FixedShift2D

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open WeakExchange WeakExchange.Outside WeakExchange.TruncatedPair WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.FixedShift2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open HubbardPlane (torQbarAt torQAt formXYAt)
open scoped Matrix ComplexOrder BigOperators ComplexConjugate

local instance instDecidableEqSitesTurn {L : ℕ} : DecidableEq (Sites .d2 L) :=
  inferInstanceAs (DecidableEq (Fin 2 → ZMod L))

variable {L p l : ℕ} [NeZero L] [NeZero p]

/-- **The form of the measured pair on a random partition.** -/
theorem qbar_partAt (W : Window) (hα : W.α = turn) (R : ℝ) (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbarAt W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x) := by
  rw [pair_qbar_eq_kernelQbar, part_factor P φ χ hχ ω, ← factorQbar_eq_kernelQbar]
  exact factor_average_2DAt W hα _ rfl R _

lemma formXY_mulAt (δ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (v : Fin 2 → ℂ) :
    formXYAt δ A B (fun i => c * v i) = ‖c‖ ^ 2 * formXYAt δ A B v := by
  have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M *ᵥ (fun i => c * v i) = fun i => c * (M *ᵥ v) i := by
    intro M
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  unfold formXYAt
  rw [h, h, sq2_mul, sq2_mul, sq2_mul]
  split_ifs <;> ring

/-- The form is quadratic. -/
lemma torQbar_mulAt (δ : ℝ) (n₀ s₀ : ℕ) (χ F : HubbardPlane.T2 L → Fin 2 → ℂ) (c : ℂ) :
    torQbarAt δ n₀ s₀ χ (fun x i => c * F x i) = ‖c‖ ^ 2 * torQbarAt δ n₀ s₀ χ F := by
  have h : ∀ a : Fin 2, torQAt δ χ (fun x i => c * F x i) a = fun s => ‖c‖ ^ 2 * torQAt δ χ F a s := by
    intro a
    funext s
    unfold torQAt
    have e : ∀ x : HubbardPlane.T2 L, formXYAt δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + Pi.single a (s : ZMod L))))
        ((fun i => c * F (x + Pi.single a (s : ZMod L)) i) - fun i => c * F x i) =
        ‖c‖ ^ 2 * formXYAt δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + Pi.single a (s : ZMod L))))
          (F (x + Pi.single a (s : ZMod L)) - F x) := by
      intro x
      rw [← formXY_mulAt]
      congr 1
      funext i
      simp only [Pi.sub_apply]
      ring
    simp only [e, ← Finset.mul_sum]
    ring
  unfold torQbarAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]
  unfold HubbardPlane.scaleAvg
  simp only [← Finset.mul_sum]
  simp only [mul_left_comm _ (‖c‖ ^ 2), ← Finset.mul_sum]

/-- **The integrand of the mean of `qbar` in `D_chi`**, with the weight of the label. -/
theorem weight_qbar_partAt (W : Window) (hα : W.α = turn) (R : ℝ) (P : PartDraw .d2 L p l) (φ : TJConf (Sites .d2 L) → ℂ)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partSpinLabelWeight P φ ω * (scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ =
      R ^ 2 * ∑ Y : Finset (Sites .d2 L), torQbarAt W.δ W.n W.s (partLabelSpinor P ω)
        (fun x i => partLabelSpinor P ω x i * partAmp P φ χ ω Y x) := by
  rw [qbar_partAt W hα R P φ χ hχ ω, mul_left_comm, Finset.mul_sum]
  refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
  by_cases h : partSpinLabelWeight P φ ω = 0
  · have e : (fun x i => partLabelSpinor P ω x i * partAmp P φ χ ω Y x) = fun x i => (0 : ℂ) * partLabelSpinor P ω x i := by
      funext x i
      unfold partAmp
      rw [amp_zero_of_weight P φ ω h]; ring
    rw [h, zero_mul]
    exact ((congrArg (torQbarAt W.δ W.n W.s (partLabelSpinor P ω)) e).trans
      ((torQbar_mulAt W.δ W.n W.s _ _ 0).trans (by simp))).symm
  · have h0 : 0 < partSpinLabelWeight P φ ω := lt_of_le_of_ne (partSpinLabelWeight_nonneg P φ ω) (Ne.symm h)
    set c : ℂ := ((1 / Real.sqrt (partSpinLabelWeight P φ ω) : ℝ) : ℂ) with hc
    have e : (fun x i => partLabelSpinor P ω x i * partBeta P φ χ ω Y x) =
        fun x i => c * (partLabelSpinor P ω x i * partAmp P φ χ ω Y x) := by
      funext x i
      unfold partBeta partAmp partNormOneHoleAmp
      rw [ite_eq_right h]
      have hr : ∀ A B : ℂ, A = B → partLabelSpinor P ω x i * ((χ x : ℂ) * (c * A)) =
          c * (partLabelSpinor P ω x i * ((χ x : ℂ) * B)) := by
        intro A B hAB
        rw [hAB]; ring
      exact hr _ _ rfl
    have hn : partSpinLabelWeight P φ ω * ‖c‖ ^ 2 = 1 := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt h0.le]
      field_simp
    have t := (congrArg (torQbarAt W.δ W.n W.s (partLabelSpinor P ω)) e).trans (torQbar_mulAt W.δ W.n W.s _ _ c)
    refine (congrArg (partSpinLabelWeight P φ ω * ·) t).trans ?_
    beta_reduce
    rw [← mul_assoc, hn, one_mul]
    rfl

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]

def meshFormAt [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y, torQbarAt W.δ W.n W.s (cbar l v ω)
    (fun x i => cbar l v ω x i * amplAt l v Y (F Y) ω x)

def meshQAt [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) : ℝ :=
  ∫ ω, meshFormAt W l v F ω ∂allMeasure (T2 L) (T2 L)

omit [NeZero p] in
lemma torQbar_zeroAt (W : Window) (u : T2 L → Fin 2 → ℂ) :
    torQbarAt W.δ W.n W.s u (fun _ _ => 0) = 0 := by
  simpa using torQbar_mulAt W.δ W.n W.s u u 0

/-- On a jittered grid the measured form is the same integral with the
labels indexed by the whole torus, including the unused indices. -/
theorem measured_meshAt (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (W : Window) (hα : W.α = turn) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : ComplexWave .d2 L) :
    (∫ ω, partSpinLabelWeight P φ ω * (Absorb.scalePair (partRawPair P φ ω) χ hχ).qbar W R Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      R^2 * @meshQAt _ L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ) := by
  unfold meshQAt
  rw [← integral_const_mul]
  symm
  refine (Pad.transport (V := Sites .d2 L) (cellPad_inj hp) _ _ ?_).2
  intro ω b
  erw [weight_qbar_partAt W hα R P φ χ hχ ω]
  unfold meshFormAt
  erw [padded_direction hp hl P ω b]
  by_cases h : Pad.Good b
  · rw [ite_eq_left h]
    refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
    refine congrArg (torQbarAt W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_left h]
  · rw [ite_eq_right h]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun Y _ => ?_)
    refine Eq.trans ?_ (torQbar_zeroAt W (partLabelSpinor P ω))
    refine congrArg (torQbarAt W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_right h, mul_zero]

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
/-- Energy in physical units equals the kinetic energy of the family minus
the mean of the unnormalized quadratic form, both multiplied by R². -/
theorem D_meshAt (hL : 3 ≤ L) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (W : Window) (hα : W.α = turn) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : ComplexWave .d2 L) :
    D_chiC p l W R χ hχ φ =
      R^2 * (kinG (CrudeGrad.cutSector χ φ) -
        (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
          @meshQAt _ L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ))) := by
  unfold D_chiC partSingleMean2DC weightedKinetic
  erw [mul_sub, CrudeGrad.kinG_cut hL χ φ, ← Law.mean_scale]
  exact congrArg (_ - ·) (congrArg (uniformLaw (PartDraw .d2 L p l)).mean
    (funext fun P => measured_meshAt hp hl P W hα R χ hχ φ))

end SquareTJ.Large31
