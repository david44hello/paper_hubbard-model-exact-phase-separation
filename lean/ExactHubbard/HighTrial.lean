-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NumberSlices
public import ExactHubbard.TorusTranslation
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

open Leaf Join
variable {d : Dim} {Z : Interaction d} {a₀ U μ ρ δ b ξ : ℝ} {e : ℝ → ℝ}

theorem rounded_trial (hu : 0 < U) (hlim : Z.Limit U a₀ e) (hs : supportLine (domain d U) e ρ μ)
    (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ h ≤ torusSites d L, (h:ℝ) ≤ ρ * volume d U L ∧ ρ * volume d U L < (h:ℝ)+1 ∧
      ∃ ψ ∈ sectorH d L h, ‖ψ‖ = 1 ∧
        grand Z U a₀ μ Finset.univ 0 ψ + (μ*ρ-e ρ) * volume d U L ≤ η * volume d U L := by
  have hε : 0 < η/2 := by positivity
  obtain ⟨τ,ht,hnear⟩ := hlim.2 _ hs.1 _ hε
  have hv := volume_tendsto d hu
  filter_upwards [hnear,hv.eventually_ge_atTop (1/τ),
    hv.eventually_ge_atTop (|μ|/(η/2))] with L hnear hτ hm
  intro inst hL
  have hR := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hp : 0 < volume d U L := div_pos (torusSites_pos_real d) hR
  let h := ⌊ρ * volume d U L⌋₊
  have h₁ : (h:ℝ) ≤ ρ * volume d U L := Nat.floor_le (mul_pos hρ hp).le
  have h₂ : ρ * volume d U L < (h:ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : h ≤ torusSites d L := by
    have h₃ : (h:ℝ) ≤ polaronR d U ^ d.toNat * volume d U L :=
      h₁.trans (mul_le_mul_of_nonneg_right hs.1.2 hp.le)
    rw [volume,mul_div_cancel₀ _ hR.ne'] at h₃
    exact_mod_cast h₃
  let n := torusSites d L - h
  have he : (torusSites d L:ℝ) - (n:ℝ) = h := by
    unfold n
    rw [Nat.cast_sub hh]
    ring
  have hd : |((torusSites d L:ℝ) - n) / volume d U L - ρ| < τ := by
    rw [he,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr h₁)),neg_sub,
      sub_lt_comm,lt_div_iff₀ hp]
    linarith only [h₂,(div_le_iff₀ ht).mp hτ]
  have hcost := hnear hL n (by unfold n; omega) hd
  obtain ⟨χ,hχ,hne⟩ := projected_nonzero d L h
  have hnz : ∃ ψ ∈ electronSector (V d L × Fin 2) n, ψ ≠ 0 := ⟨χ,hχ.2,hne⟩
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector (Z.ham U L) _ hnz
  refine ⟨h,hh,h₁,h₂,ψ,hψ,h1,?_⟩
  have hL3 := le_trans (by decide : 3 ≤ 4) hL.1
  rw [grand_sector Z hu _ _ hL3 hψ h1,hg]
  exact ground_cost hp (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hm)
    (he.le.trans h₁) (by rw [he]; exact h₂) hcost


theorem high_contact (hU : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (H : Contacts Z U b) (hξ : 0 < ξ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∃ p : ℝ, Lowest Z U H.a₀ H.m L p ∧ |p - H.p| ≤ ξ ∧
    ∃ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L ∧
      (1-9*b)*rhoStarConst d * volume d U L ≤ (h:ℝ) ∧
      ∃ ψ ∈ sectorH d L h, ∃ hn : ‖ψ‖ = 1,
        (Pure (d := d) ψ hn).energy Z U H.a₀ H.m Finset.univ 0 ≤ (-p+ξ)*volume d U L := by
  have hx := Sec1.rhoStarConst_pos d
  have he : 0 < upper d b := mul_pos (by linarith only [hb.2]) hx
  have hd := mul_pos hb.1 hx
  filter_upwards [rounded_trial hU H.limit H.right he (half_pos hξ),
    Leaf.floor d Z U H.a₀ H.E _ _ _ hU H.limit H.right (half_pos hξ),
    (volume_tendsto d hU).eventually_ge_atTop (1/(b*rhoStarConst d))] with L ht hf hv
  intro inst heven
  have hV : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hU) _)
  obtain ⟨h,hh,h₁,h₂,ψ,hψ,hn,hcost⟩ := ht heven
  obtain ⟨p,hl,φ,hφ,hmin⟩ := Low.exists_lowest d Z hU H.a₀ H.m L
  have h₃ : -p * volume d U L ≤ grand Z U H.a₀ H.m Finset.univ 0 ψ := hl.2 ⟨ψ,hn,rfl⟩
  have h₄ : -(H.p+ξ/2) * volume d U L ≤ grand Z U H.a₀ H.m Finset.univ 0 φ :=
    hf heven φ hφ
  change grand Z U H.a₀ H.m Finset.univ 0 ψ + H.p * volume d U L ≤ _ at hcost
  refine ⟨p,hl,?_,h,hh,h₁,?_,ψ,hψ,hn,?_⟩
  · rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hV <;>
      linarith only [hcost,h₃,h₄,hmin,mul_pos hξ hV]
  · unfold upper at h₂
    linarith only [h₂,(div_le_iff₀ hd).mp hv]
  change (∑ _i : Fin 1, grand Z U H.a₀ H.m Finset.univ 0 ψ) ≤ _
  rw [Fin.sum_univ_one]
  linarith only [hmin,h₄,hcost]

end ExactHubbard.Coherent
