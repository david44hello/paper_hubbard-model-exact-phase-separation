-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalBonds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Remove
variable {d : Dim} {L : ℕ} [NeZero L]
private lemma expect_smul_real (T : Op d L) (c : ℝ) (ψ : Vec d L) :
    expect T ((c : ℂ) • ψ) = c ^ 2 * expect T ψ := by
  rw [expect, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, expect]
  ring

lemma grand_smul (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L)
    (κ : V d L → ℝ) (c : ℝ) (ψ : Vec d L) :
    grand Z U a₀ μ A κ ((c : ℂ) • ψ) = c ^ 2 * grand Z U a₀ μ A κ ψ := by
  unfold grand
  simp_rw [expect_smul_real]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum' : (∑ x ∈ A, κ x * (c ^ 2 * expect (doubleOp x) ψ)) =
      c ^ 2 * ∑ x ∈ A, κ x * expect (doubleOp x) ψ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum']
  ring

def Minimizes (Z : Interaction d) (U a₀ μ : ℝ) (κ : V d L → ℝ) (ψ : Vec d L) : Prop :=
  ‖ψ‖ = 1 ∧ ∀ φ : Vec d L, ‖φ‖ = 1 →
    grand Z U a₀ μ Finset.univ κ ψ ≤ grand Z U a₀ μ Finset.univ κ φ

theorem exists_tilted (Z : Interaction d) (U a₀ μ : ℝ) (κ : V d L → ℝ) :
    ∃ ψ, Minimizes Z U a₀ μ κ ψ := by
  let g : Vec d L → ℝ := grand Z U a₀ μ Finset.univ κ
  have hcont_exp : ∀ T : Op d L, Continuous (fun ψ : Vec d L => expect T ψ) := by
    intro T
    have hT : Continuous T := T.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (continuous_id.inner hT)
  have hcont : Continuous g := by
    dsimp [g, grand]
    refine Continuous.sub (Continuous.add ?_ ?_) (continuous_const.mul (hcont_exp _))
    · refine continuous_const.mul (Continuous.sub (hcont_exp _) ?_)
      exact continuous_finsetSum _ fun x _ => continuous_const.mul (hcont_exp _)
    · exact continuous_const.mul (continuous_norm.pow 2)
  have hcomp : IsCompact (Metric.sphere (0 : Vec d L) 1) := isCompact_sphere 0 1
  let e₀ : Vec d L := EuclideanSpace.single ∅ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : Vec d L => v ∅) h0
    simp [e₀] at this
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  let u₀ : Vec d L := ((‖e₀‖⁻¹ : ℝ) : ℂ) • e₀
  have hu₀ : u₀ ∈ Metric.sphere (0 : Vec d L) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [u₀]
    rw [norm_smul]
    simp [he₀_pos.ne']
  obtain ⟨φ, hφ_sp, hmin⟩ := hcomp.exists_isMinOn ⟨u₀, hu₀⟩ hcont.continuousOn
  have hφ1 : ‖φ‖ = 1 := mem_sphere_zero_iff_norm.mp hφ_sp
  exact ⟨φ,hφ1,fun χ hχ => hmin (mem_sphere_zero_iff_norm.mpr hχ)⟩

variable {Z : Interaction d} {U a₀ μ : ℝ} {κ : V d L → ℝ} {ψ : Vec d L}

lemma homogeneous (h : Minimizes Z U a₀ μ κ ψ) (φ : Vec d L) :
    ‖φ‖^2 * grand Z U a₀ μ Finset.univ κ ψ ≤ grand Z U a₀ μ Finset.univ κ φ := by
  by_cases he : φ = 0
  · simp [he,grand,expect]
  have hp := norm_pos_iff.mpr he
  have hn : ‖((‖φ‖⁻¹:ℝ):ℂ) • φ‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hh := h.2 _ hn
  rw [grand_smul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm] at hh
  exact hh

lemma variational_change (h : Minimizes Z U a₀ μ κ ψ) (x : V d L) :
    0 ≤ grand Z U a₀ μ Finset.univ κ (rest (d := d) x ψ) +
      grand Z U a₀ μ Finset.univ κ (removeDown x ψ) - grand Z U a₀ μ Finset.univ κ ψ := by
  have hh := add_le_add (homogeneous h (rest (d := d) x ψ)) (homogeneous h (removeDown x ψ))
  rw [← add_mul, mass, h.1, one_pow, one_mul] at hh
  exact sub_nonneg.mpr hh

lemma charge_change (x : V d L) (ψ : Vec d L) :
    changeAt (d := d) x ψ (chargeOp (d := d) Finset.univ) = expect (doubleOp x) ψ := by
  rw [chargeOp,change_sub,localVacancies,localDoublons,change_sum,change_sum]
  simp [vacancy_change (d := d),occupation_change (d := d)]

lemma all_doubles (x : V d L) (ψ : Vec d L) :
    changeAt (d := d) x ψ (localDoublons (d := d) Finset.univ) = -expect (doubleOp x) ψ := by
  simp [localDoublons,change_sum,occupation_change (d := d)]

lemma tilt_change (x : V d L) (ψ : Vec d L) (κ : V d L → ℝ) :
    (∑ y, κ y * expect (doubleOp y) (rest (d := d) x ψ)) +
    (∑ y, κ y * expect (doubleOp y) (removeDown x ψ)) -
    (∑ y, κ y * expect (doubleOp y) ψ) = -(κ x * expect (doubleOp x) ψ) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [← mul_add,← mul_sub]
  change (∑ y, κ y * changeAt (d := d) x ψ (doubleOp y)) = _
  simp [occupation_change (d := d)]

theorem region_gain (h : Minimizes Z U a₀ μ κ ψ) (x : V d L) (hU : 0 < U) (hm : 0 ≤ μ) :
    0 ≤ changeAt (d := d) x ψ (regionOp Z U Finset.univ) + κ x * expect (doubleOp x) ψ := by
  have hc := charge_change x ψ
  have hg := variational_change h x
  have ht := tilt_change x ψ κ
  have hmass := mass x ψ
  refine nonneg_of_mul_nonneg_right ?_
    (pow_pos (HubbardSurface.polaronR_pos d hU) 2)
  unfold grand at hg
  unfold changeAt at hc ⊢
  have h1 := mul_nonneg hm (doubleOp_expect_nonneg x ψ)
  linarith only [hg, h1, congrArg (fun z : ℝ => μ*z) hc,
    congrArg (fun z : ℝ => a₀*regionVol (d := d) U (Finset.univ : SetOfSites d L)*z) hmass,
    congrArg (fun z : ℝ => polaronR d U ^ 2 * z) ht]

end Remove

end ExactHubbard
