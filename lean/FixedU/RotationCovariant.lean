-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Iteration
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys Spin
open scoped InnerProductSpace
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L} {T : ℕ → Family d L} {U : ℝ}

def shiftMap (t : V d L) (u : Occupation d L → ℝ) : Vec d L →L[ℂ] Vec d L :=
  LinearMap.toContinuousLinearMap
    { toFun := pull (shiftO (d := d) t) u
      map_add' := by intro x y; ext S; simp [pull_apply,mul_add]
      map_smul' := by intro c ψ; ext S; simp [pull_apply,mul_left_comm] }

lemma shift_clm (t : V d L) (u : Occupation d L → ℝ) (ψ : Vec d L) :
    shiftMap t u ψ = pull (shiftO (d := d) t) u ψ := rfl

lemma Covariant.total (ha : Covariant A) (t : V d L) {u : Occupation d L → ℝ}
    (hu : shiftSigns (d := d) t u) :
    Transports (shiftO (d := d) t) u (total A) (total A) := by
  unfold BeforeCut.total
  have h := Transports.sumOn Finset.univ A (fun S => A (shiftS (d := d) t S)) (ha t u hu)
  rw [Equiv.sum_comp (shiftS (d := d) t) A] at h
  exact h

lemma Covariant.diff (ha : Covariant A) (hb : Covariant B) : Covariant (A-B) :=
  fun _ _ hu S => (ha _ _ hu S).sub (hb _ _ hu S)

lemma Covariant.scale (ha : Covariant A) (z : ℂ) : Covariant (z • A) :=
  fun _ _ hu S => (ha _ _ hu S).smul _

lemma Covariant.diag (ha : Covariant A) : Covariant (diag A) := by
  intro t u hu S
  rw [diag_apply,diag_apply,pinchDoublons,pinchDoublons,
    show (shiftS (d := d) t S).card = S.card from Finset.card_map _]
  exact Transports.sumOn _ _ _ fun j =>
    (((transport_localDoublonProj t u S j).mul (ha t u hu S)).mul (transport_localDoublonProj t u S j))

lemma Covariant.bracket (ha : Covariant A) (hb : Covariant B) : Covariant (bracket A B) := by
  intro t u hu S
  let e := shiftS (d := d) t
  let f := fun X Y : SetOfSites d L =>
    if X ∪ Y = e S ∧ (X ∩ Y).Nonempty then A X * B Y - B Y * A X else 0
  have he : BeforeCut.bracket A B (e S) = ∑ X, ∑ Y, f (e X) (e Y) := by
    have h (x : SetOfSites d L) : (∑ y, f (e x) (e y)) = ∑ y, f (e x) y :=
      Equiv.sum_comp e (f (e x))
    simp_rw [h]
    exact (Equiv.sum_comp e (fun x => ∑ y, f x y)).symm
  rw [he,BeforeCut.bracket]
  refine Transports.sumOn _ _ _ fun X => Transports.sumOn _ _ _ fun Y => ?_
  have hu' : e X ∪ e Y = e (X ∪ Y) := (Finset.map_union X Y (f := (Equiv.addLeft t).toEmbedding)).symm
  have hi : e X ∩ e Y = e (X ∩ Y) := (Finset.map_inter X Y (f := (Equiv.addLeft t).toEmbedding)).symm
  have hm : (e (X ∩ Y)).Nonempty ↔ (X ∩ Y).Nonempty := Finset.map_nonempty
  unfold f
  simp only [hu',hi,hm,Equiv.apply_eq_iff_eq]
  split
  · exact ((ha t u hu X).mul (hb t u hu Y)).sub ((hb t u hu Y).mul (ha t u hu X))
  · exact Transports.zero _ _

lemma Covariant.power (ha : Covariant A) (hb : Covariant B) (k : ℕ) :
    Covariant (adPower A B k) := by
  induction k with
  | zero => exact hb
  | succ _ ih => exact ha.bracket ih

lemma Covariant.term (ha : Covariant A) (U : ℝ) (k : ℕ) :
    Covariant (stepTerm U A k) :=
  (((generator_covariant ha U).power ha k).scale _).diff
    (((generator_covariant ha U).power (ha.diff ha.diag) k).scale _)

lemma SumsTo.applied (hs : SumsTo T A) (S : SetOfSites d L) (ψ : Vec d L) :
    HasSum (fun k => T k S ψ) (A S ψ) :=
  (ContinuousLinearMap.apply ℂ (Vec d L) ψ).hasSum (hs S)

lemma SumsTo.covariant (hs : SumsTo T A) (ht : ∀ k, Covariant (T k)) : Covariant A := by
  intro t u hu S ψ
  have h1 := hs.applied S (pull (shiftO (d := d) t) u ψ)
  have h2 := (shiftMap t u).hasSum (hs.applied (shiftS (d := d) t S) ψ)
  have he (k : ℕ) : T k S (pull (shiftO (d := d) t) u ψ) =
      shiftMap t u (T k (shiftS (d := d) t S) ψ) := ht k t u hu S ψ
  simp_rw [he] at h1
  exact h1.unique h2

end BeforeCut

end FixedU
