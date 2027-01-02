-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from the planar estimates listed in NOTICE. Earlier Apache-licensed portions retain that license.
module

public import ExactHubbard.SharpEnergy
public import ExactHubbard.SharpIsolate
public import FixedU.Large31EndGrad
import all FixedU.Large31EndGrad
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000

namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Flex
open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

/-- **Target 2**: Internal gradient bound for `gl31`, `gr31` summed over `v, Y, a`.
The leading factor `1 + 2 * δ` has explicit universal constant `2` (uniform in `δ`). -/
theorem end_grad_boundSharp (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ C_b : ℝ, 0 < C_b ∧
      ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (κ ϑ₀ : ℝ) (F : Fam L),
        5 ≤ l → C_b * l ≤ L → 8 * b + 4 ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l →
        0 < κ → κ ≤ 1 / 4 → 0 < ϑ₀ → 4 * ϑ₀ * (l : ℝ) ≤ (2 ^ (K - 1) : ℕ) →
        1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2 →
        C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) ≤ 1 / 4 →
        (∀ Y, IsHoleFamily Y (F Y)) →
        ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω,
          (∑ a : Fin 2, ∑ x : T2 L,
            if cellIdx l v x = cellIdx l v (x + ee a) then
              ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
                gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
                ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
            else 0) ∂allMeasure (T2 L) (T2 L) ≤
        (1 + 2 * δ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y +
          (L : ℝ) ^ 2 * (C_b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
  obtain ⟨b₁, hb₁⟩ := lemma_4_2Sharp (δ / 1024) (by positivity) (by linarith)
  obtain ⟨Cgap, hCgap, Hgap⟩ := gapSum
  refine ⟨max b₁ 2, le_max_right _ _, ?_⟩
  intro b hb
  obtain ⟨_, _, hL42⟩ := hb₁ b ((le_max_left b₁ 2).trans hb)
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  refine ⟨max (Cgap + 2) (3 * C_line b + 120 * Cgap), by have := C_line_pos b; positivity, ?_⟩
  intro _ L _ l K κ ϑ₀ F hl hCL hL8b hK1 hK2 hκ hκ1 hϑ _ _ hsmall hf
  set C_b := max (Cgap + 2) (3 * C_line b + 120 * Cgap) with hCb
  have hCb_gap : Cgap ≤ C_b := le_trans (by linarith) (le_max_left _ _)
  have hCb_2 : (2 : ℝ) ≤ C_b := le_trans (by linarith) (le_max_left _ _)
  have hCb_big : 3 * C_line b + 120 * Cgap ≤ C_b := le_max_right _ _
  have hL2 : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLgap : Cgap * l ≤ L := by nlinarith
  set θ := C_line b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ)) with hθ
  have hθ_pos : 0 < θ := by
    have := C_line_pos b
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    positivity
  have hθ1 : 0 < 1 - θ := by linarith
  have hδ1024 : 0 < 1 - δ / 1024 := by linarith
  -- Algebraic coefficient bounds
  have hcoef_main : (1 + δ) / ((1 - θ) * (1 - δ / 1024)) ≤ 1 + 2 * δ + 3 * θ := by
    rw [div_le_iff₀ (mul_pos hθ1 hδ1024)]
    nlinarith [sq_nonneg δ, sq_nonneg θ, mul_nonneg hδ.le hθ_pos.le]
  have hcoef_jump : (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) ≤ 60 * ϑ₀ / δ := by
    have h1 : 1 + δ⁻¹ ≤ 2 / δ := by
      rw [inv_eq_one_div, add_div' _ _ _ hδ.ne', div_le_div_iff_of_pos_right hδ]
      linarith
    have h2 : 1 / (1 - θ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hθ1 (by norm_num)]; linarith
    have h3 : (1 + δ⁻¹) / (1 - θ) ≤ 8 / (3 * δ) := by
      calc (1 + δ⁻¹) / (1 - θ) = (1 + δ⁻¹) * (1 / (1 - θ)) := by ring
        _ ≤ (2 / δ) * (4 / 3) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 8 / (3 * δ) := by ring
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 20 * ϑ₀)
    have h5 : 8 / (3 * δ) * (20 * ϑ₀) ≤ 60 * ϑ₀ / δ := by
      rw [show 8 / (3 * δ) * (20 * ϑ₀) = (160 / 3) * (ϑ₀ / δ) by ring,
          show 60 * ϑ₀ / δ = 60 * (ϑ₀ / δ) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h4.trans h5
  -- Per `(v, Y)` integral bound
  have hone : ∀ v Y,
      ∫ ω, (∑ a : Fin 2, ∑ x : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
            gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
            ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
        else 0) ∂allMeasure (T2 L) (T2 L) ≤
      (1 + 2 * δ + 3 * θ) * adjustedSharp l v F b κ δ Y +
        (60 * ϑ₀ / δ) * ∑ a : Fin 2,
          ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) := by
    intro v Y
    have hsp := energy_splitSharp b l v Y (useCell l v Y κ) (F Y) (by omega) (by omega) hL8b (hf Y)
      (δ / 1024) (by positivity) (by linarith)
    have iFree := hsp.1
    have iDip := hsp.2.1
    have iJump : ∀ a : Fin 2, Integrable
        (fun ω => jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω))
        (allMeasure (T2 L) (T2 L)) := fun a =>
      (Hgap L l K a F (fun v _ B x => badSiteB b l v B x) hl hLgap hK1 hK2 hf
        (fun v _ ω x hf' => flipped_imp_badSite b l v ω x hf')).1 v Y
    set α₁ := (1 + δ) / ((1 - θ) * (1 - δ / 1024)) with hα₁
    set α₂ := (1 + δ⁻¹) / (1 - θ) * (20 * ϑ₀) with hα₂
    have iRHS : Integrable (fun ω =>
        α₁ * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
          (1 - δ / 1024) * kappaSharp * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) +
        α₂ * ∑ a : Fin 2, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω))
        (allMeasure (T2 L) (T2 L)) :=
      ((iFree.sub (iDip.const_mul _)).const_mul α₁).add
        ((integrable_finsetSum _ fun a _ => iJump a).const_mul α₂)
    have hpt : ∀ ω,
        (∑ a : Fin 2, ∑ x : T2 L,
          if cellIdx l v x = cellIdx l v (x + ee a) then
            ‖gr31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x) -
              gl31 b l K ϑ₀ κ v Y (F Y) ω a (cellIdx l v x)‖ ^ 2 /
              ((lenCell l L a.val (cellIdx l v x a).val : ℝ) - 1) ^ 2
          else 0) ≤
        α₁ * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
          (1 - δ / 1024) * kappaSharp * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) +
        α₂ * ∑ a : Fin 2, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) := by
      intro ω
      obtain ⟨M, hM_supp, hM_est⟩ := hL42 L l v Y ω hL8b
      set β_use : T2 L → ℂ := fun x =>
        if Sec l v (useCell l v Y κ) ω x then amplAt l v Y (F Y) ω x else 0
      have hβ0 : ∀ y, Flipped l v ω y → β_use y = 0 := fun y hy => by
        dsimp only [β_use]
        split_ifs
        · exact amplAt_eq_zero_of_flipped hy
        · rfl
      have h42 := (hM_est β_use hβ0).1
      rw [freeE_betaUse_eq, dipE_betaUse_eq (by omega)] at h42
      have hstar : freeStarE b l v Y ω (M β_use) ≤
          (1 / (1 - δ / 1024)) * (freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
            (1 - δ / 1024) * kappaSharp * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ1024]
        linarith
      have hpw := end_grad_pointwise (g := F Y) hl hL2 hK1 hK2 hκ hϑ hδ hsmall M hM_supp
      refine hpw.trans (add_le_add ?_ le_rfl)
      have h1 := mul_le_mul_of_nonneg_left hstar (by positivity : 0 ≤ (1 + δ) / (1 - θ))
      refine h1.trans_eq ?_
      rw [hα₁, ← mul_assoc, div_mul_div_comm, mul_one]
    have hint := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity)
      iRHS (Filter.Eventually.of_forall hpt)
    erw [integral_add ((iFree.sub (iDip.const_mul _)).const_mul α₁)
        ((integrable_finsetSum _ fun a _ => iJump a).const_mul α₂),
      integral_const_mul, integral_sub iFree (iDip.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun a _ => iJump a] at hint
    -- Show `0 ≤ adjustedSharp l v F b κ δ Y` from `lemma_4_2Sharp`
    have hadj_nn : 0 ≤ adjustedSharp l v F b κ δ Y := by
      unfold adjustedSharp
      rw [← integral_const_mul, ← integral_sub iFree (iDip.const_mul _)]
      refine integral_nonneg fun ω => ?_
      obtain ⟨M, _, hM_est⟩ := hL42 L l v Y ω hL8b
      set β_use : T2 L → ℂ := fun x =>
        if Sec l v (useCell l v Y κ) ω x then amplAt l v Y (F Y) ω x else 0
      have hβ0 : ∀ y, Flipped l v ω y → β_use y = 0 := fun y hy => by
        dsimp only [β_use]; split_ifs; exact amplAt_eq_zero_of_flipped hy; rfl
      have h42 := (hM_est β_use hβ0).1
      rw [freeE_betaUse_eq, dipE_betaUse_eq (by omega)] at h42
      have hsnn : 0 ≤ freeStarE b l v Y ω (M β_use) := by
        unfold freeStarE
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      change 0 ≤ freeP l v (useCell l v Y κ) ω (amplAt l v Y (F Y) ω) -
        (1 - δ / 1024) * kappaSharp * dipP b l v Y (useCell l v Y κ) ω (amplAt l v Y (F Y) ω)
      nlinarith only [h42, hsnn, hδ1024]
    have hjump_nn : 0 ≤ ∑ a : Fin 2,
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun ω => by
        unfold jumpTotal
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · exact le_rfl
    exact hint.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef_main hadj_nn)
      (mul_le_mul_of_nonneg_right hcoef_jump hjump_nn))
  -- Sum over `v, Y`
  refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => hone v Y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound `3 * θ * ∑ v, ∑ Y, adjustedSharp ≤ 3 * θ * L² * kinG F`
  have hadj_le : ∑ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y ≤ (L : ℝ) ^ 2 * kinG F := by
    have h1 : ∀ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y ≤ kinG F := by
      intro v
      unfold kinG
      refine Finset.sum_le_sum fun Y _ => ?_
      have hE := (energy_splitSharp b l v Y (useCell l v Y κ) (F Y)
        (by omega) (by omega) hL8b (hf Y) (δ/1024) (by positivity) (by linarith)).2.2.2.2
      have hG := avgG_nn l v Y F b κ
      have hR := avgR_nn l v Y F κ
      have hc : 0 ≤ (1-δ/1024)*alphaSharp :=
        mul_nonneg (by linarith) (by unfold alphaSharp; have := kappaSharp_pos; positivity)
      refine le_trans ((le_add_of_nonneg_right (mul_nonneg hc hG)).trans
        ((le_add_of_nonneg_right hR).trans hE)) ?_
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
        split_ifs <;> first | exact le_rfl | exact sqnG_nonneg _
    calc ∑ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y
        ≤ ∑ _v : T2 L, kinG F := Finset.sum_le_sum fun v _ => h1 v
      _ = (Fintype.card (T2 L) : ℝ) * kinG F := by simp
      _ = (L : ℝ) ^ 2 * kinG F := by simp [ZMod.card]
  -- Bound jump sum via `gapSum`
  have hjump_le : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
      2 * ((L : ℝ) ^ 2 * (Cgap * (K : ℝ) ^ 2 * kinG F)) := by
    have hswap : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) =
        ∑ a : Fin 2, ∑ v : T2 L, ∑ Y : Finset (T2 L),
          ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) := by
      rw [← Finset.sum_product', Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_product ..
    rw [hswap, Fin.sum_univ_two]
    have hga : ∀ a : Fin 2, ∑ v : T2 L, ∑ Y : Finset (T2 L),
        ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
        (L : ℝ) ^ 2 * (Cgap * (K : ℝ) ^ 2 * kinG F) := fun a =>
      (Hgap L l K a F (fun v _ B x => badSiteB b l v B x) hl hLgap hK1 hK2 hf
        (fun v _ ω x hf' => flipped_imp_badSite b l v ω x hf')).2
    linarith [hga 0, hga 1]
  have hkin := kinG_nonneg F
  have h1 : (1 + 2 * δ + 3 * θ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y ≤
      (1 + 2 * δ) * ∑ v : T2 L, ∑ Y : Finset (T2 L), adjustedSharp l v F b κ δ Y +
        3 * θ * ((L : ℝ) ^ 2 * kinG F) := by
    have := mul_le_mul_of_nonneg_left hadj_le (by positivity : 0 ≤ 3 * θ)
    linarith
  have h2 : 60 * ϑ₀ / δ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2,
      ∫ ω, jumpTotal l v a K (badSite b l v ω) (amplAt l v Y (F Y) ω) ∂allMeasure (T2 L) (T2 L) ≤
      (L : ℝ) ^ 2 * (120 * Cgap * (ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
    have := mul_le_mul_of_nonneg_left hjump_le (by positivity : 0 ≤ 60 * ϑ₀ / δ)
    exact this.trans_eq (by ring)
  refine (add_le_add h1 h2).trans ?_
  have h3 : 3 * θ * ((L : ℝ) ^ 2 * kinG F) +
      (L : ℝ) ^ 2 * (120 * Cgap * (ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) ≤
      (L : ℝ) ^ 2 * (C_b * (κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) + ϑ₀ * (K : ℝ) ^ 2 / δ) * kinG F) := by
    have hLkin : 0 ≤ (L : ℝ) ^ 2 * kinG F := by positivity
    have hterm1 : 0 ≤ κ ^ 2 / ϑ₀ + κ + 1 / (l : ℝ) := by positivity
    have hterm2 : 0 ≤ ϑ₀ * (K : ℝ) ^ 2 / δ := by positivity
    have hc1 : 3 * C_line b ≤ C_b := by linarith
    have hc2 : 120 * Cgap ≤ C_b := by have := C_line_pos b; linarith
    rw [hθ]
    have hpart := add_le_add (mul_le_mul_of_nonneg_right hc1 hterm1)
      (mul_le_mul_of_nonneg_right hc2 hterm2)
    have hpart2 := mul_le_mul_of_nonneg_left hpart hLkin
    linarith
  linarith
end SquareTJ.Large31
