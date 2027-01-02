-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CollarTrial
public import WeakExchange.EdgeRemovalsOneBody
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
variable {cT cp c₀ ξ₀ fee : ℝ} {π : Law (Region .d3 L)}
    {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}

abbrev Replacements (T : SpinTable .d3 L) := Fin T.n → Region .d3 L → WeakExchange.Pair .d3 L

def localShare (T : SpinTable .d3 L) (π : Law (Region .d3 L))
    (A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ)
    (J : Replacements T) (a : Sites .d3 L) (i : Fin T.n) :=
  π.mean fun I => A (J i I) a

def share (T : SpinTable .d3 L) (π : Law (Region .d3 L))
    (A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ)
    (J : Replacements T) (a : Sites .d3 L) := T.ν.mean (localShare T π A J a)

lemma share_sum (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ ξ₀ A)
    (T : SpinTable .d3 L) (π : Law (Region .d3 L)) (J : Replacements T) :
    cT * (∑ a ∈ corners .d3 L G.q, share T π A J a) -
        ξ₀ * vol .d3 R (Finset.univ : Region .d3 L) ≤
      π.mean (fun I => T.ν.mean fun i => (J i I).excess W R μ Finset.univ) := by
  let V := vol .d3 R (Finset.univ : Region .d3 L)
  have h := π.mean_le fun I _ => T.ν.mean_le fun i _ =>
    (sub_le_iff_le_add.mp (hA.sum_le_excess (J i I)))
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale,Law.mean_sum] at h
  rw [sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) h
  refine congrArg (cT * ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact Law.means_commute T.ν π (fun i I => A (J i I) a)

lemma scale_fee {x y t z u v a : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (h₁ : x-u ≤ y) (h₂ : y ≤ t + a + v) (ha : 0 ≤ a) (h₃ : (1-δ)*t ≤ z) :
    x/2 ≤ z + a + (u+v) := by
  linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1-δ),
    mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-δ),h₃,
    mul_nonneg hd hu,mul_nonneg hd hv,mul_nonneg hd ha,mul_le_mul_of_nonneg_right hd' hx]

lemma scaled_layer (T : SpinTable .d3 L) (Z B : Region .d3 L) (π : Law (Region .d3 L))
    (he : (1-δ)*ε ≤ δ/4) (W : Window) (R μ : ℝ) :
    let P := fun i => Exterior.kept G.q B ((T.row i).cut Z)
    (1-δ)*π.mean (fun I => T.ν.mean fun i =>
      (P i).excess W R μ Iᶜ + ε*(P i).q W R Iᶜ) ≤
    π.mean (fun I => T.avg fun e => e.bill W G.q R μ δ Z B I) := by
  intro P
  rw [← Law.mean_scale]
  refine π.mean_le fun I _ => ?_
  rw [← Law.mean_scale]
  refine T.ν.mean_le fun i _ => ?_
  change (1-δ)*((P i).excess W R μ Iᶜ + ε*(P i).q W R Iᶜ) ≤
    (1-δ)*(P i).excess W R μ Iᶜ + δ/4 * (P i).q W R Iᶜ
  rw [mul_add,← mul_assoc (1-δ) ε]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he ((P i).q_nonneg W R Iᶜ))

theorem layer_payment (hp : CellParams L p l) (hτ : 0 < τ) (Z B : Region .d3 L)
    (hT : T.Realizes G hp hτ Z F D W μ δ η)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hc : 0 ≤ cT) (hξ : 0 ≤ ξ) (hξ₀ : 0 ≤ ξ₀) (hf : 0 ≤ fee)
    (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ ξ₀ A)
    (h : Price W π T.ν (fun i => Exterior.kept G.q B ((T.row i).cut Z)) R μ ε ξ fee) :
    ∃ J : Replacements T,
      (∀ i, 0 < T.ν.weight i → ∀ I, 0 < π.weight I →
        WeakExchange.Pair.preserves R (Exterior.kept G.q B ((T.row i).cut Z)) (J i I) Iᶜ) ∧
      cT/2 * (∑ a ∈ corners .d3 L G.q, share T π A J a) ≤
        G.meshBill hp W R μ δ τ Zᶜ F B π + fee +
        (ξ₀+ξ) * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨J,hJ,hp'⟩ := h
  refine ⟨J,hJ,?_⟩
  have hn : 0 ≤ ∑ a ∈ corners .d3 L G.q, share T π A J a :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg fun i =>
      π.mean_nonneg fun I => hA.nonneg _ a ha
  have hv : 0 ≤ vol .d3 R (Finset.univ : Region .d3 L) := by unfold vol; positivity
  have h' := scale_fee (mul_nonneg hc hn) (mul_nonneg hξ₀ hv) (mul_nonneg hξ hv) hδ hδ'
    (G.share_sum hA T π J) hp' hf (G.scaled_layer T Z B π he W R μ)
  rw [hT.layer] at h'
  linarith only [h']

end ExactHubbard.Layout
