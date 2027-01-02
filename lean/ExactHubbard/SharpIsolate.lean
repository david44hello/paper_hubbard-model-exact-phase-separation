-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from the planar estimates listed in NOTICE. Earlier Apache-licensed portions retain that license.
module

public import ExactHubbard.SharpCube
public import FixedU.Large31Isolate
import all FixedU.Large31Isolate
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000

namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond

variable [Mesh]


variable {L : ℕ} [NeZero L]

omit [Mesh] in
open Classical in
/-- **Dipole estimate** for one label. `M` is linear, and `M β` differs from `β` only at distance less than `b` from an isolated flipped site. The
estimates hold for functions `β` that vanish on the flipped sites. -/
theorem lemma_4_2Sharp (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)), 8 * b + 4 ≤ L →
      ∃ M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ),
      (∀ β x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      ∀ β : T2 L → ℂ, (∀ y, Flipped l v ω y → β y = 0) →
        (1 - δ) * freeStarE b l v Y ω (M β) + (1 - δ) * kappaSharp * dipE b l v Y ω β ≤ freeE l v ω β ∧
        ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
          ∑ x, (if Near b y x then ‖M β x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
            Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := cube_lemmaSharp δ hδ hδ1
  refine ⟨max b₁ 2, ?_⟩
  intro b hb
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  obtain ⟨Cb, hCb, K, hK, hcube⟩ :=
    hb₁ b ((le_max_left b₁ 2).trans hb)
  refine ⟨Cb, hCb, ?_⟩
  intro _ L hL₀ l v Y ω hL
  refine ⟨cubeLin b l v Y ω K, ?_, ?_⟩
  · intro β x hx
    rw [i_lin_apply] at hx
    exact i_patch_support b l v Y ω β _ x hx
  intro β hβ
  have hF (y : IsoY b l v Y ω) :=
    hcube (pbk β y.1) (by
      simpa only [pbk, i_cast_zero, add_zero] using
        hβ y.1 y.2.1)
  have hout : ∀ (y : IsoY b l v Y ω) (u : Z2), (∃ j, (b : ℤ) ≤ |u j|) →
      (fun y : IsoY b l v Y ω => K (pbk β y.1)) y u = pbk β y.1 u :=
    fun y u hu => hK (pbk β y.1) u hu
  have hstar : freeStarE b l v Y ω
      (cubeMap b l v Y ω β (fun y => K (pbk β y.1))) =
        (∑ y : IsoY b l v Y ω, boxE b (K (pbk β y.1))) +
          resE b l v Y ω β :=
    i_star_ledger b l v Y ω β (fun y => K (pbk β y.1)) hb2 hL hout
  have hfree := i_free_ledger b l v Y ω β hL
  rw [i_lin_apply]
  refine ⟨?_, ?_⟩
  · have hsum :
        (1 - δ) *
            (∑ y : IsoY b l v Y ω, boxE b (K (pbk β y.1))) +
          (1 - δ) * kappaSharp *
            (∑ y : IsoY b l v Y ω, ∑ a, ‖pbk β y.1 (ez a) - pbk β y.1 (-ez a)‖ ^ 2) ≤
          ∑ y : IsoY b l v Y ω, boxE' b (pbk β y.1) := by
      calc
        _ = ∑ y : IsoY b l v Y ω,
            ((1 - δ) * boxE b (K (pbk β y.1)) +
              (1 - δ) * kappaSharp * ∑ a, ‖pbk β y.1 (ez a) - pbk β y.1 (-ez a)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun y _ => (hF y).1
    have hR := i_residual_nonneg b l v Y ω β
    rw [hstar, hfree, i_dip_eq b l v Y ω β]
    nlinarith only [hsum, mul_nonneg (le_of_lt hδ) hR]
  · intro y hy hi
    let s : IsoY b l v Y ω := ⟨y, hy, hi⟩
    have hdiff := i_diff_eq b l v Y ω β
      (fun y => K (pbk β y.1)) hb2 hL hout s
    have hmass : (∑ x : T2 L, if Near b s.1 x then ‖β x‖ ^ 2 else 0) =
        ∑ u ∈ box b, ‖pbk β s.1 u‖ ^ 2 :=
      i_sum_near b (by omega) s.1 (fun x => ‖β x‖ ^ 2)
    have hbond := i_local_bond_eq b l v Y ω β hL s
    rw [hdiff, hmass, hbond]
    exact (hF s).2
end SquareTJ.Large31
