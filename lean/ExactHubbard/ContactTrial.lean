-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TestSector
public import ExactHubbard.CompareSector
public import ExactHubbard.Few
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {Z : Interaction d} {a₀ U μ ρ δ : ℝ} {e : ℝ → ℝ}

theorem trial (hu : 0 < U) (hlim : Z.Limit U a₀ e) (hs : supportLine (domain d U) e ρ μ)
    (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ h ≤ torusSites d L, (h:ℝ) ≤ ρ * volume d U L ∧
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
  refine ⟨h,hh,h₁,ψ,hψ,h1,?_⟩
  have hL3 := le_trans (by decide : 3 ≤ 4) hL.1
  rw [grand_sector Z hu _ _ hL3 hψ h1,hg]
  exact ground_cost hp (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hm)
    (he.le.trans h₁) (by rw [he]; exact h₂) hcost

lemma small_cost (d : Dim) (hρ : 0 < ρ) :
    ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ L : ℕ, ∀ [NeZero L],
    cost (d := d) U ε (fun _ => 1) (Finset.univ : SetOfSites d L) ≤ ρ * volume d U L := by
  have hj : Tendsto exchangeJ atTop (𝓝 (0:ℝ)) :=
    (tendsto_nhdsWithin_iff.mp small_exchange).1
  have ht := hj.pow 3
  rw [zero_pow (by decide : (3:ℕ) ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hρ)] with U hu h
  intro ε he L inst
  have hr := polaronR_pos d hu
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have heq : polaronR d U ^ 2 * exchangeJ U * polaronR d U ^ d.toNat = 1 := by
    rw [mul_right_comm,radius_identity d hu,exchangeJ]
    field_simp
  have hb : ε^2 * exchangeJ U ^ 3 ≤ ρ :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he.1 he.2)).trans (le_of_lt h)
  rw [cost,Finset.sum_const,sites_card,nsmul_eq_mul,mul_one,volume,← mul_div_assoc,
    le_div_iff₀ (pow_pos hr _)]
  calc
    _ = (ε^2 * exchangeJ U ^ 3 * torusSites d L) *
        (polaronR d U ^ 2 * exchangeJ U * polaronR d U ^ d.toNat) := by ring
    _ ≤ _ := by rw [heq,mul_one]; exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

lemma defect_bound {L : ℕ} [NeZero L] (hR : 1 ≤ polaronR d U)
    {p η : ℝ} {ψ : Vec d L} (ε : ℝ)
    (ht : -p * volume d U L - cost (d := d) U ε (fun _ => 1) (Finset.univ : SetOfSites d L) ≤
      grand Z U a₀ μ Finset.univ (fun _ => 1) ψ)
    (hc : cost (d := d) U ε (fun _ => 1) (Finset.univ : SetOfSites d L) ≤ ρ/2 * volume d U L)
    (ha : grand Z U a₀ μ Finset.univ 0 ψ ≤ (-p+η)*volume d U L)
    (hη : η ≤ ρ/2) : expect (D d L) ψ ≤ ρ * volume d U L := by
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (zero_lt_one.trans_le hR) _)
  have he : ∑ x : V d L, expect (doubleOp x) ψ = expect (D d L) ψ := by
    simp [D,expect,LinearMap.sum_apply,inner_sum]
  have hd : 0 ≤ expect (D d L) ψ := by
    rw [← he]; exact Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _
  simp only [grand,Pi.zero_apply,zero_mul,one_mul,Finset.sum_const_zero,sub_zero,he] at ha ht
  linarith only [ha,ht,hc,mul_le_mul_of_nonneg_right hη hv.le,
    le_mul_of_one_le_left hd (one_le_pow₀ (n := 2) hR)]

end ExactHubbard.Leaf
