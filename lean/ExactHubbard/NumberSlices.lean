-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowDeduction
public import ExactHubbard.DefectCost
public import FixedU.ProbeLocal
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

def slice (ψ : Vec d L) (n : ℕ) :=
  localElectronProj (Finset.univ : SetOfSites d L) n ψ

lemma slice_apply (ψ : Vec d L) (n : ℕ) (X : Occupation d L) :
    slice (d := d) ψ n X = if X.card = n then ψ X else 0 := by
  simp [slice,localElectronProj,countProj_apply]

lemma slice_mem (ψ : Vec d L) (n : ℕ) :
    slice (d := d) ψ n ∈ electronSector (V d L × Fin 2) n := by
  intro X hx
  rw [slice_apply,ite_eq_right hx]

def sizes (d : Dim) (L : ℕ) := Finset.range (2*torusSites d L+1)

lemma slice_sum (ψ : Vec d L) :
    ∑ n ∈ sizes d L, slice (d := d) ψ n = ψ := by
  ext X
  have hcard := Finset.card_le_univ X
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card (V d L) = torusSites d L
    from card_site d.toNat L] at hcard
  have hh : X.card ∈ sizes d L := Finset.mem_range.mpr (by omega)
  simp [slice_apply,hh]

lemma slice_mean (ψ : Vec d L) (A : Op d L)
    (hc : Commute A (localElectrons Finset.univ)) :
    ∑ n ∈ sizes d L, expect A (slice (d := d) ψ n) = expect A ψ := by
  have h (n : ℕ) : ⟪slice (d := d) ψ n,A (slice (d := d) ψ n)⟫_ℂ =
      ⟪slice (d := d) ψ n,A ψ⟫_ℂ := by
    have he : A (slice (d := d) ψ n) = slice (d := d) (A ψ) n :=
      LinearMap.congr_fun ((commute_localElectrons_iff _ _).mp hc n).eq _
    rw [he,PiLp.inner_apply,PiLp.inner_apply]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [slice_apply,slice_apply]
    split <;> simp
  simp only [expect,h,← Complex.re_sum,← sum_inner,slice_sum (d := d)]

lemma grand_sum (Z : Interaction d) (U a₀ μ : ℝ) (hl : 3 ≤ L) (ψ : Vec d L) :
    ∑ n ∈ sizes d L, grand Z U a₀ μ Finset.univ 0 (slice (d := d) ψ n) =
      grand Z U a₀ μ Finset.univ 0 ψ := by
  have hh : Commute (Z.ham U L) (localElectrons Finset.univ) := by
    rw [← Full.pieces_total,total]
    refine Commute.sum_left _ _ _ fun S _ => ?_
    have h := Full.local_pieces Z U hl S
    exact (larger_local (Finset.subset_univ _) h.outside h.electrons).2
  have hc : Commute (chargeOp (d := d) (L := L) Finset.univ) (localElectrons Finset.univ) := by
    rw [chargeOp,localVacancies_eq,add_sub_cancel_right]
    exact ((Commute.one_left _).smul_left _).sub_left (Commute.refl _)
  have hr := hh.add_left (hc.smul_left ((2*d.toReal:ℝ):ℂ))
  rw [← region_total Z U hl] at hr
  have hmass := slice_mean (d := d) ψ 1 (Commute.one_left _)
  simp only [expect_one (d := d)] at hmass
  simp only [grand,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hmass,
    slice_mean (d := d) ψ _ hc,slice_mean (d := d) ψ _ hr]

theorem floor (d : Dim) : Floor d := by
  intro Z U a₀ e ρ μ δ hu hlim hs hδ
  filter_upwards [sector_floor hu hlim hs hδ] with L hlow
  intro inst hl ψ hn
  let b := -(μ*ρ-e ρ+δ)*volume d U L
  have h (n : ℕ) (hmem : n ∈ sizes d L) :
      b * ‖slice (d := d) ψ n‖^2 ≤ grand Z U a₀ μ Finset.univ 0 (slice (d := d) ψ n) := by
    let y := slice (d := d) ψ n
    have hy := slice_mem (d := d) ψ n
    by_cases he : y = 0
    · simp [show slice (d := d) ψ n = 0 from he,grand,expect]
    have hne := norm_ne_zero_iff.mpr he
    let c := (‖y‖⁻¹:ℝ)
    have hunit : ‖(c:ℂ) • y‖ = 1 := by
      simp [c,norm_smul,Complex.norm_real,hne]
    have hlb := hlow hl n (Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) _
      (Submodule.smul_mem _ (c:ℂ) hy) hunit
    rw [Remove.grand_smul] at hlb
    change b ≤ c^2 * grand Z U a₀ μ Finset.univ 0 y at hlb
    unfold c at hlb
    rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos (norm_pos_iff.mpr he) _)] at hlb
    exact hlb
  have hmass := slice_mean (d := d) ψ 1 (Commute.one_left _)
  simp only [expect_one (d := d),hn,one_pow] at hmass
  have hsum := Finset.sum_le_sum h
  rw [← Finset.mul_sum,hmass,mul_one,grand_sum Z _ _ _ ((by decide : 3 ≤ 4).trans hl.1)] at hsum
  exact hsum

theorem cost_control (U C₀ ε : ℝ) (hu : 0 < U) (hc : 0 ≤ C₀)
    (Z : Interaction d) (hZ : Z.Bounds U C₀ ε) : CostControl Z U C₀ ε := by
  filter_upwards [hZ.2.2] with L hL
  intro inst he
  exact interaction_cost hu hc (hL he)

theorem low_line (h : LowLaw d) : LowLineLaw d := low_from_estimates cost_control (floor d) h

end ExactHubbard.Leaf
