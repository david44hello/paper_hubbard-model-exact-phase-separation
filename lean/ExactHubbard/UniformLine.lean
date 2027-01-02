-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.AllEvents
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U : ℝ} {P : Setup d ν}

/-- Local eventual estimates along a compact interval suffice even for
sectors whose densities depend on the size. -/
lemma uniform_on {a b : ℝ} (R : ℕ → ℝ → Prop)
    (h : ∀ x ∈ Set.Icc a b, ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ L : ℕ in atTop, ∀ y : ℝ, |y-x| < τ → R L y) :
    ∀ᶠ L : ℕ in atTop, ∀ y ∈ Set.Icc a b, R L y := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have seq (i : ℕ) : ∃ L : ℕ, ∃ y ∈ Set.Icc a b, i ≤ L ∧ ¬R L y := by
    obtain ⟨L,hf,hl⟩ := (hbad.and_eventually (eventually_ge_atTop i)).exists
    push Not at hf
    obtain ⟨y,hy,hr⟩ := hf
    exact ⟨L,y,hy,hl,hr⟩
  choose L y hy hl hr using seq
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hl tendsto_id
  obtain ⟨x,hx,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hy
  obtain ⟨τ,hτ,hgood⟩ := h x hx
  obtain ⟨i,hi,hi'⟩ := (((ht.comp hφ.tendsto_atTop).eventually hgood).and
    (Metric.tendsto_nhds.mp hd τ hτ)).exists
  rw [Real.dist_eq] at hi'
  exact hr (φ i) (hi _ hi')

namespace Plan

variable (W : Plan P U)

lemma segment : ∀ x ∈ Set.Icc (lower d P.b) (upper d P.b), W.H.E x = W.H.m*x-W.H.p := by
  have hρ := Sec1.rhoStarConst_pos d
  have hlt : lower d P.b < upper d P.b :=
    mul_lt_mul_of_pos_right (by linarith only [P.hb.2]) hρ
  have hm : W.H.m = W.H.m' := by
    have hz := W.zero
    unfold Contacts.slopeCost at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
      (by norm_num))).resolve_right (mul_pos P.hb.1 hρ).ne')
  apply chord W.H.convex W.H.left.1 W.H.right.1 hlt.le
  · intro y hy
    unfold Contacts.p
    linarith only [W.H.right.2 y hy]
  · have hx := W.H.left.2 _ W.H.right.1
    rw [← hm] at hx
    unfold Contacts.p
    linarith only [hx, W.H.right.2 _ W.H.left.1]
  · unfold Contacts.p; ring

def approx (W : Plan P U) (δ : ℝ) (L : ℕ) (y : ℝ) : Prop :=
  ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L, (h:ℝ) / volume d U L = y →
    polaronR d U ^ 2 * (W.Z.minimum U L (torusSites d L-h) +
      W.H.a₀ * exchangeJ U * torusSites d L + 2*d.toReal*h) / volume d U L ≤
      W.H.m*y-W.H.p + δ

theorem uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ y ∈ Set.Icc (lower d P.b) (upper d P.b), W.approx δ L y := by
  apply uniform_on
  intro x hx
  have hdom : x ∈ domain d U :=
    ⟨W.H.left.1.1.trans hx.1,hx.2.trans W.H.right.1.2⟩
  obtain ⟨τ,hτ,h⟩ := W.H.limit.2 x hdom _ (half_pos hδ)
  have hc : ContinuousAt (fun y : ℝ => W.H.m*y) x := by fun_prop
  obtain ⟨σ,hσ,hsmall⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hδ)
  refine ⟨min τ σ,lt_min hτ hσ,?_⟩
  filter_upwards [h] with L hl
  intro y hy inst he k hk hky
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have h₃ := hsmall (x := y) (by rw [Real.dist_eq]; exact h₂)
  rw [Real.dist_eq] at h₃
  have heq : (torusSites d L:ℝ) - ((torusSites d L-k:ℕ):ℝ) = k := by
    rw [Nat.cast_sub hk]; ring
  have h₄ := hl he (torusSites d L-k) (by omega)
  dsimp only at h₄
  rw [heq,hky,W.segment x hx] at h₄
  linarith only [(abs_le.mp (h₄ h₁)).2,(abs_lt.mp h₃).1]

end Plan

end ExactHubbard.Space
