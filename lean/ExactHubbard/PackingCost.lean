-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PackEnergy
public import ExactHubbard.Templates
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L M r : ℕ} [NeZero L] [NeZero M]
  {Z : Interaction d} {U C₀ ε δ B : ℝ}

lemma surface_cost (d : Dim) (hr : 2*r < L) (hb : 0 ≤ B)
    (h : 4 * (d.toNat:ℝ) * r * B ≤ (δ/2) * L) :
    2 * B * (((innerBox (d := d) (L := L) r)ᶜ).card:ℝ) ≤ (torusSites d L:ℝ) * (δ/2) := by
  apply (mul_le_mul_of_nonneg_left (card_innerBox_compl_le (d := d) hr)
    (show 0 ≤ 2*B by positivity)).trans
  have hp := mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) (d.toNat-1))
  rw [torusSites,Nat.cast_pow,show (L:ℝ)^d.toNat = L * (L:ℝ)^(d.toNat-1) by
    rw [← pow_succ',Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]]
  linarith only [hp]

lemma normalization {q p : ℕ} (d : Dim) (L M : ℕ) [NeZero L] [NeZero M]
    (F G : ℝ) :
    ((q:ℝ)*(F + torusSites d L * δ) + (p:ℝ)*(G + torusSites d L * δ) +
      B * ((torusSites d M:ℝ) - (q+p:ℝ) * torusSites d L) + torusSites d M * δ) /
      torusSites d M =
    share d L M q * (F/torusSites d L + δ) + share d L M p * (G/torusSites d L + δ) +
      B*(1-(share d L M q + share d L M p)) + δ := by
  have hl := torusSites_pos_real (L := L) d
  have hm := torusSites_pos_real (L := M) d
  unfold share
  field_simp

lemma chosen_cut (d : Dim) (U C₀ ε : ℝ) (hd : 0 < δ) :
    ∃ r : ℕ, 3 ≤ r ∧ ε * exchangeJ U / r ≤ δ/2 ∧ ∀ᶠ L : ℕ in atTop,
      2*r < L ∧ 4 * (d.toNat:ℝ) * r * budget d U C₀ ε ≤ (δ/2)*L := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := half_pos hd
  obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop 3).and
    (ht.eventually_ge_atTop (ε * exchangeJ U / (δ/2)))).exists
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  refine ⟨r,hr,(div_le_iff₀ hp).mpr (by rw [mul_comm (δ/2)]; exact (div_le_iff₀ he).mp h),?_⟩
  filter_upwards [eventually_gt_atTop (2*r),
    ht.eventually_ge_atTop (4 * (d.toNat:ℝ) * r * budget d U C₀ ε / (δ/2))] with L hl hh
  exact ⟨hl,by rw [mul_comm (δ/2)]; exact (div_le_iff₀ he).mp hh⟩

lemma tile_cost (hu : 0 < U) (hc : 0 < C₀) (he : 0 ≤ ε)
    (hz : Z.Bounds U C₀ ε) (hA : Z.BoundsAt U C₀ ε L)
    (hr : 3 ≤ r) (hl : 2*r < L) (hδ : ε * exchangeJ U / r ≤ δ/2)
    (hs : 4 * (d.toNat:ℝ) * r * budget d U C₀ ε ≤ (δ/2)*L)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    expect (finiteOp (finite Z U r) L) ψ +
      2 * budget d U C₀ ε * (((innerBox (d := d) (L := L) r)ᶜ).card:ℝ) ≤
        expect (Z.ham U L) ψ + torusSites d L * δ := by
  have h := (abs_le.mp (cutoff_error hz hA hr (by omega) hn)).1
  have hv := surface_cost d hl (budget_pos d hu hc he).le hs
  linarith only [h,hv,mul_le_mul_of_nonneg_left hδ (torusSites_pos_real (L := L) d).le]

end ExactHubbard.Full
