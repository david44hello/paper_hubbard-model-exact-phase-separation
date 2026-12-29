-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TorusGrand
public import ExactHubbard.Balance
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface HubbardCoexistence.Phys

variable {d : Dim} {U b : ℝ} {Z : Interaction d}

lemma volume_tendsto (d : Dim) (hu : 0 < U) :
    Tendsto (volume d U) atTop atTop := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^d.toNat) atTop atTop :=
    (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0)).comp tendsto_natCast_atTop_atTop
  unfold volume
  simpa only [torusSites,Nat.cast_pow,div_eq_mul_inv] using
    ht.atTop_mul_const (inv_pos.mpr (pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat))

lemma ground_cost {η E A m h ρ V : ℝ} (hv : 0 < V)
    (hm : |m| ≤ η/2 * V) (h₁ : h ≤ ρ * V) (h₂ : ρ * V < h + 1)
    (hA : |A / V - E| ≤ η/2) :
    A - m*h + (m*ρ - E)*V ≤ η*V := by
  have hleft : A ≤ (η/2 + E)*V :=
    (div_le_iff₀ hv).mp (sub_le_iff_le_add.mp (abs_le.mp hA).2)
  have hright : m*(ρ*V - h) ≤ η/2 * V :=
    (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr h₁)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (by linarith only [h₂])).trans hm)
  linarith only [hleft,hright]

namespace Contacts

theorem probes (H : Contacts Z U b) (hu : 0 < U) (hb : b ≤ 1/16)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ ψ : Vec d L, ‖ψ‖ = 1 ∧
        grand Z U H.a₀ H.m Finset.univ 0 ψ + H.p * volume d U L ≤ η * volume d U L ∧
        ∀ X, ψ X ≠ 0 → (torusSites d L:ℝ) - X.card ≤ upper d b * volume d U L := by
  have hε : 0 < η/2 := by positivity
  obtain ⟨τ,ht,hnear⟩ := H.limit.2 _ H.right.1 _ hε
  have hv := volume_tendsto d hu
  filter_upwards [hnear,hv.eventually_ge_atTop (1/τ),
    hv.eventually_ge_atTop (|H.m|/(η/2))] with L hnear hτ hm
  intro inst hL
  have hR := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hp : 0 < volume d U L := div_pos (torusSites_pos_real d) hR
  have hρ : 0 < upper d b :=
    mul_pos (by linarith only [hb]) (Sec1.rhoStarConst_pos d)
  let h := ⌊upper d b * volume d U L⌋₊
  have h₁ : (h:ℝ) ≤ upper d b * volume d U L := Nat.floor_le (mul_pos hρ hp).le
  have h₂ : upper d b * volume d U L < (h:ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : h ≤ torusSites d L := by
    have h₃ : (h:ℝ) ≤ polaronR d U ^ d.toNat * volume d U L :=
      h₁.trans (mul_le_mul_of_nonneg_right H.right.1.2 hp.le)
    rw [volume,mul_div_cancel₀ _ hR.ne'] at h₃
    exact_mod_cast h₃
  let n := torusSites d L - h
  have he : (torusSites d L:ℝ) - (n:ℝ) = h := by
    unfold n
    rw [Nat.cast_sub hh]
    ring
  have hd : |((torusSites d L:ℝ) - n) / volume d U L - upper d b| < τ := by
    rw [he,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr h₁)),neg_sub,
      sub_lt_comm,lt_div_iff₀ hp]
    linarith only [h₂,(div_le_iff₀ ht).mp hτ]
  have hcost := hnear hL n (by unfold n; omega) hd
  obtain ⟨χ,hχ,hne⟩ := projected_nonzero d L h
  have hnz : ∃ ψ ∈ electronSector (V d L × Fin 2) n, ψ ≠ 0 := ⟨χ,hχ.2,hne⟩
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector (Z.ham U L) _ hnz
  refine ⟨ψ,h1,?_,?_⟩
  · have hL3 := le_trans (by decide : 3 ≤ 4) hL.1
    rw [grand_sector Z hu _ _ hL3 hψ h1,hg,p]
    exact ground_cost hp (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hm)
      (he.le.trans h₁) (by rw [he]; exact h₂) hcost
  · intro X hx
    have hcard : X.card = n := Classical.byContradiction fun hX => hx (hψ X hX)
    rw [hcard,he]
    exact h₁

end Contacts
end ExactHubbard
