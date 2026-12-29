-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTrial
public import ExactHubbard.LayerPayment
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {cT cp c₀ ξ₀ fee : ℝ} {π : Law (Region .d2 L)}
    {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

abbrev PlanarReplacements (T : SpinTable .d2 L) := Fin T.n → Region .d2 L → WeakExchange.Pair .d2 L

def planeLocalShare (T : SpinTable .d2 L) (π : Law (Region .d2 L))
    (A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ)
    (J : PlanarReplacements T) (a : Sites .d2 L) (i : Fin T.n) :=
  π.mean fun I => A (J i I) a

def planeShare (T : SpinTable .d2 L) (π : Law (Region .d2 L))
    (A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ)
    (J : PlanarReplacements T) (a : Sites .d2 L) := T.ν.mean (planeLocalShare T π A J a)

lemma planar_share_sum (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ ξ₀ A)
    (T : SpinTable .d2 L) (π : Law (Region .d2 L)) (J : PlanarReplacements T) :
    cT * (∑ a ∈ corners .d2 L G.q, planeShare T π A J a) -
        ξ₀ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π.mean (fun I => T.ν.mean fun i => (J i I).excess W R μ Finset.univ) := by
  let V := vol .d2 R (Finset.univ : Region .d2 L)
  have h := π.mean_le fun I _ => T.ν.mean_le fun i _ =>
    (sub_le_iff_le_add.mp (hA.sum_le_excess (J i I)))
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale,Law.mean_sum] at h
  rw [sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) h
  refine congrArg (cT * ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact Law.means_commute T.ν π (fun i I => A (J i I) a)

lemma planar_scaled_layer (T : SpinTable .d2 L) (Z B : Region .d2 L) (π : Law (Region .d2 L))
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

theorem planar_layer_payment {n p₁ l₁ : ℕ} [NeZero p] [NeZero p₁]
    {F : Heat.Family (Fin n) .d2 L} (Z B : Region .d2 L)
    (hT : PlanarCost.Sample T p p₁ l l₁ G.q F Z D W μ δ τ η)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hc : 0 ≤ cT) (hξ : 0 ≤ ξ) (hξ₀ : 0 ≤ ξ₀) (hf : 0 ≤ fee)
    (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ ξ₀ A)
    (h : Price W π T.ν (fun i => Exterior.kept G.q B ((T.row i).cut Z)) R μ ε ξ fee) :
    ∃ J : PlanarReplacements T,
      (∀ i, 0 < T.ν.weight i → ∀ I, 0 < π.weight I →
        WeakExchange.Pair.preserves R (Exterior.kept G.q B ((T.row i).cut Z)) (J i I) Iᶜ) ∧
      cT/2 * (∑ a ∈ corners .d2 L G.q, planeShare T π A J a) ≤
        π.mean (PlanarCost.layerPrice p p₁ l l₁ W G.q R μ δ τ Z B F) + fee +
        (ξ₀+ξ) * vol .d2 R (Finset.univ : Region .d2 L) := by
  obtain ⟨J,hJ,hp'⟩ := h
  refine ⟨J,hJ,?_⟩
  have hn : 0 ≤ ∑ a ∈ corners .d2 L G.q, planeShare T π A J a :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg fun i =>
      π.mean_nonneg fun I => hA.nonneg _ a ha
  have hv : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := by unfold vol; positivity
  have h' := scale_fee (mul_nonneg hc hn) (mul_nonneg hξ₀ hv) (mul_nonneg hξ hv) hδ hδ'
    (G.planar_share_sum hA T π J) hp' hf (G.planar_scaled_layer T Z B π he W R μ)
  simp_rw [hT.layer] at h'
  linarith only [h']

end ExactHubbard.Layout
