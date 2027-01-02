-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ChainProof
public import ExactHubbard.LowProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)


/-- One error function for all choices of the interaction bounds. -/
def universalLoss (_ : ℕ) (ℓ : ℝ) := ℓ * Real.exp (-ℓ/6)

theorem universal_fast {s : ℝ} (hs : 2 ≤ s) : Fast s universalLoss := by
  constructor
  · intro i ℓ h
    exact mul_nonneg ((pow_nonneg (by linarith : 0 ≤ s) _).trans h) (Real.exp_pos _).le
  intro n δ hδ
  filter_upwards [(fast_exp one_pos hs).2 (n+1) δ hδ] with i hi
  intro ℓ hℓ
  refine le_trans (le_of_eq ?_) (hi ℓ hℓ)
  unfold universalLoss
  rw [pow_succ]
  ring

/-- The threshold for the tilt is fixed before the density parameter and
the collar width. The explicit top error depends only on the top side. -/
theorem uniform_cutoff_chain (d : Dim) (C₀ : ℝ) (hc₀ : 0 < C₀) :
    ∀ α : ℝ, 0 < α → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
    ∀ c ∈ Set.Ioc (0:ℝ) c₀, ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.Canonical → G.M = M →
    G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U →
    ∀ a₀ μ : ℝ, G.Chain Z U a₀ μ ε b α c (universalLoss G.k (G.scale U G.k)) := by
  obtain ⟨C,hC,hp⟩ := price_law d C₀ hc₀
  let D := 2*C+2
  have hd : 0 < D := by unfold D; positivity
  have hf := face_pos d hd
  intro α hα
  refine ⟨min 1 (α / faceCost d D),lt_min zero_lt_one (div_pos hα hf),?_⟩
  intro b hb M hM c h
  have hc : c ∈ Set.Ioc (0:ℝ) 1 := ⟨h.1,h.2.trans (min_le_left _ _)⟩
  have hα' : faceCost d D * c ≤ α := (le_div_iff₀' hf).mp (h.2.trans (min_le_right _ _))
  filter_upwards [hp b hb c hc,ready_scales d hM hb hc hd,
    eventually_ge_atTop (3*D),eventually_ge_atTop (2:ℝ),eventually_gt_atTop (breakScale d b)] with S hprice hready hD hs ht
  have hR := radii d
  have hR₂ : Tendsto (fun U => polaronR d U ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hR
  filter_upwards [hprice,eventually_ge_atTop (16:ℝ),hR.eventually_ge_atTop 9,
    hR₂.eventually_ge_atTop (4*D*(2:ℝ)^d.toNat),
    hR₂.eventually_ge_atTop (32 * 4^d.toNat * (S+1)^d.toNat / (c*b/16))]
    with U hnode hU hr hmax hsmall
  intro ε he Z L inst hev hA G hcan hM' hscale hg a₀ μ
  have hu : 0 < U := by linarith
  have h₁ := hready U hu L G hM' hscale.1 hg
  have h₂ := hnode Z ε he L hev hA G hcan hscale hg
  have h₃ := G.fine_budget hu hb.1 hc.1 hr hs ht hsmall hA he.2 hcan hscale
  have hscale' : 3*D ≤ G.scale U G.k := by
    have he : G.scale U G.k = G.mult G.k * G.scale U 0 := by
      rw [scale,scale,sideAt,sideAt,G.base,one_mul,Nat.cast_mul,mul_div_assoc]
    rw [he]
    exact (hD.trans hscale.1).trans (le_mul_of_one_le_left (G.positive_scale hu 0).le
      (by exact_mod_cast G.positive G.k))
  have hbound := G.chain_of_ready h₁ hU (by linarith) hmax he hα' a₀ μ
    (G.from_prices hu hb hc.1 hC h₂ h₃ (combined_terms hA) a₀ μ)
  obtain ⟨κ,hκ,htilt,henergy⟩ := hbound
  have hv := div_pos (torusSites_pos_real (L := L) d) (pow_pos (polaronR_pos d hu) d.toNat)
  have hmono : fixedLoss D (G.scale U G.k) * volume d U L ≤
      universalLoss G.k (G.scale U G.k) * volume d U L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale' (Real.exp_pos _).le) hv.le
  refine ⟨κ,hκ,fun s hs X hx => (htilt s hs X hx).trans (add_le_add le_rfl hmono),?_⟩
  intro ψ
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hmono (sq_nonneg ‖ψ‖)) _).trans (henergy ψ)

end ExactHubbard.Layout

namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU HubbardSurface

/-- The finite-size version takes the actual norm bounds on that torus.
The side threshold is uniform in the interaction. -/
theorem low_finite (d : Dim) :
    ∀ C₀ B : ℝ, 0 < C₀ → 1 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L →
    ∀ Z : Interaction d, Z.BoundsAt U C₀ ε L →
    ∀ a₀ : ℝ, ∀ q : ℕ, 10 ≤ (q:ℝ)/polaronR d U → q ∣ L →
    ∀ O : Region d L, UnionGrid (d := d) q O → ∀ P : Law (Draw d q), ProductLaw (d := d) P B →
    ∀ μ ∈ Set.Icc (0:ℝ) B, ∀ p : ℝ, Lowest Z U a₀ μ L p →
    ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ f φ : Ensemble d L, ∀ η ∈ Set.Icc (0:ℝ) 1,
    φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L →
    LowBound Z U a₀ ε μ p C q O P κ f φ η := by
  intro C₀ B hc hb
  refine ⟨overall d B C₀,overall_pos d hb hc,?_⟩
  filter_upwards [eventually_ge_atTop (24:ℝ),eventually_ge_atTop (4*Remove.allowance d C₀),
    (Layout.radii d).eventually_ge_atTop 1] with U hu hcost hr
  intro ε he L inst hL Z hZ a₀ q hq hd O ho P hP μ hm p hl κ hk f φ η hη hφ
  exact low_bound ⟨hZ,hu,hcost,hr,hc,he,hm,hL⟩
    hl hb hq hd hP ho hη hφ f κ hk

end ExactHubbard.Join
