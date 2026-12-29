-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EntangledSwap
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

variable {d : Dim} {L : ℕ} [NeZero L] {P : Occupation d L}
  {s : SignRule (V d L × Fin 2)} {g : Occupation d L → ℝ}
  {T : Op d L} {S A : SetOfSites d L}

lemma matrix_apply (T : Op d L) (φ : Vec d L) (X : Occupation d L) :
    T φ X = ∑ Y, T (EuclideanSpace.single Y 1) X * φ Y := by
  rw [sum_entries (d := d)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have he : (EuclideanSpace.single Y (φ Y) : Vec d L) =
      φ Y • EuclideanSpace.single Y 1 := by ext; simp
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]

lemma eval_vector (T : Op d L) (φ : Vec d L) :
    ⟪φ,T φ⟫_ℂ = eval (d := d) T (fun X Y => ⟪φ X,φ Y⟫_ℂ) := by
  simp only [eval,PiLp.inner_apply,RCLike.inner_apply,matrix_apply (d := d) T φ,
    Finset.sum_mul,mul_assoc]

lemma eval_sum {ι : Type} [Fintype ι] (T : Op d L)
    (F : ι → Occupation d L → Occupation d L → ℂ) :
    ∑ i, eval (d := d) T (F i) =
      eval (d := d) T (fun X Y => ∑ i, F i X Y) := by
  unfold eval
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun X _ => by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

lemma sum_cross (hg : Swap.Gauge s g) (hT : Swap.Natural P g T)
    (F : Occupation d L → Occupation d L → ℂ) :
    (∑ Z, ⟪cross P g F Z,T (cross P g F Z)⟫_ℂ) =
      eval (d := d) T (fun X Y => ∑ B, ⟪F X B,F Y B⟫_ℂ) := by
  simp_rw [cross_act hT F]
  rw [cross_inner P hg]
  change (∑ B, ⟪(WithLp.toLp 2 (fun X => F X B) : Vec d L),
    T (WithLp.toLp 2 (fun X => F X B))⟫_ℂ) = _
  simp_rw [eval_vector (d := d)]
  exact eval_sum T (fun B X Y => ⟪F X B,F Y B⟫_ℂ)

variable {ι : Type} [Fintype ι]

def wave (P : Occupation d L) (g : Occupation d L → ℝ)
    (F : Occupation d L → Occupation d L → EuclideanSpace ℂ ι) (i : ι)
    (Z : Occupation d L) : Vec d L := cross P g (fun X Y => F X Y i) Z

lemma wave_left (hg : Swap.Gauge s g) (hT : Swap.Natural P g T)
    (F : Occupation d L → Occupation d L → EuclideanSpace ℂ ι) :
    (∑ i, ∑ Z, ⟪wave P g F i Z,T (wave P g F i Z)⟫_ℂ) =
      eval (d := d) T (fun X Y => ∑ B, ⟪F X B,F Y B⟫_ℂ) := by
  simp_rw [wave,sum_cross hg hT]
  rw [eval_sum]
  congr 1; funext X Y; rw [Finset.sum_comm]; simp only [PiLp.inner_apply]

lemma wave_right (hg : Swap.Gauge s g) (hT : Swap.Natural Pᶜ g T)
    (F : Occupation d L → Occupation d L → EuclideanSpace ℂ ι) :
    (∑ i, ∑ Z, ⟪wave P g F i Z,T (wave P g F i Z)⟫_ℂ) =
      eval (d := d) T (fun X Y => ∑ B, ⟪F B X,F B Y⟫_ℂ) := by
  have hh : wave (d := d) Pᶜ g (Function.swap F) = wave (d := d) P g F := by
    funext i Z; exact cross_swap P g (fun X Y => F X Y i) Z
  simp_rw [← hh]
  exact wave_left hg hT (Function.swap F)

end ExactHubbard.Coherent
