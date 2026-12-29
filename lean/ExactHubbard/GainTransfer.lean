-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DenseGain
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore
variable {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c c₅ C C₀ ε ζ δ : ℝ} {Z : Interaction d} {H : Contacts Z U b}

def SparseLine (H : Contacts Z U b) (ε C δ : ℝ) :=
  ∀ s : G.Record, ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ f : Ensemble d L, LowLineBound H ε C δ G.q (G.sparse s) G.draws κ f

theorem mixed_of_gain (hp : G.Prepared H ε C₀ ζ c C) (hc : 0 < C) {hu : 0 < U}
    (hg : G.Gain H ε c c₅ (δ/2) hu) (hl : G.SparseLine H ε C (δ/2)) :
    G.MixedComparison H ε c c₅ δ := by
  intro s hs hm κ hk ψ ho hn
  let f := Pure (d := d) ψ hn
  have hb := hp.regime.density.1
  have h₁ := G.draws.mean_le (fun t _ => G.after_clear hp hg hs hm hk ho hn t)
  simp only [Law.mean_add,Law.mean_const] at h₁
  have h₂ := G.strip_payment hu hb hp.regime.radius hp.base hp.boundary hs ho hn hp.wide
  have h₃ := G.sparse_energy hp.regime hc hp.surface hp.error
    (by linarith only [hp.base]) hp.slopes hs ho hn hp.wide G.draws κ (hl s κ hk f)
  have h₄ := mul_le_mul_of_nonneg_right hp.small (mul_nonneg
    (pow_pos (G.positive_scale hu 0) (d.toNat-1)).le (G.payment_nn U s ψ))
  unfold interface at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄]

lemma all_sparse_lines (H : Contacts Z U b) (hu : 0 < U) {S : ℝ}
    (h : ∀ q : ℕ, 10 ≤ (q:ℝ) / polaronR d U →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
      ∀ O : Region d L, UnionGrid (d := d) q O → ∀ P : Law (Draw d q),
      ProductLaw (d := d) P 1 → ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
      ∀ f : Ensemble d L, LowLineBound H ε C δ q O P κ f) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ G : Layout d L, G.scale U 0 ∈ Set.Icc 10 S → G.SparseLine H ε C δ := by
  let Q : Finset ℕ := (Finset.range (⌈S * polaronR d U⌉₊ + 1)).filter
    (fun q => 10 ≤ (q:ℝ) / polaronR d U)
  have ha := (eventually_all_finset Q).mpr (fun q hq => h q (Finset.mem_filter.mp hq).2)
  filter_upwards [ha] with L hL
  intro inst he G hG s κ hk f
  rw [G.scale_base] at hG
  have hq : G.q ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hG.1⟩
    exact_mod_cast ((div_le_iff₀ (polaronR_pos d hu)).mp hG.2).trans (Nat.le_ceil _)
  exact hL G.q hq he G.grid.divides _ (G.union_inside s .void 10) G.draws G.draws_product κ hk f

end ExactHubbard.Layout
