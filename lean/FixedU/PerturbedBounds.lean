-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ThermoZProof
public import FixedU.ExchangeZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace
variable {d : Dim} {L h : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}

/-- The half-filled normalization exists on all even tori for every
admissible perturbation. -/
theorem exchange_limit (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    Spin.ExchangeLimit Z J (-rawEZ Z J C₀ ε 0 / J) := by
  intro η hη
  obtain ⟨n,hn⟩ := local_uniform_of_hasLimit (hasLimit_rawZ hA hj hc he)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) (mul_pos hη hj)
  filter_upwards [eventually_ge_atTop n] with L hL
  intro inst ht
  have hb := hn L 0 ht (Nat.zero_le _) hL (by simp [holeDensity]; positivity)
  rw [Real.dist_eq,rawZ_eq] at hb
  rw [neg_div,← sub_div,neg_sub_neg,abs_div,abs_of_pos hj,div_le_iff₀ hj,abs_sub_comm]
  exact hb.le

theorem total_perturbation (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (hL : 2*Z.range < L) (ht : IsEvenTorusSize L)
    (hh : h ≤ torusSites d L) {ψ : Vec d L} (hp : ψ ∈ sectorP d L h) (h1 : ‖ψ‖ = 1) :
    |expect (Z.total L) ψ| ≤ shortFactor d C₀ * J * h + ε * J * torusSites d L := by
  have hZ := zbound_unscaled hA hL ht hj hc Finset.univ ψ hp.1 h1
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (expandTwo (d := d) (Finset.univ : SetOfSites d L)))
    (fun x _ _ => vacancy_nonneg (d := d) ψ x)
  rw [sum_vacancyMean_sectorP hh hp,h1,one_pow,mul_one] at hsum
  rw [Finset.card_univ,hn] at hZ
  rw [Perturbation.total,expect_sum_op]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hZ.trans ?_))
  · refine Finset.sum_le_sum fun S _ => ?_
    split
    · rename_i hh
      have hs : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        Finset.disjoint_left.mp hh hx (Finset.mem_univ x)
      simp [hs,term_empty_eq_zero hA hL ht,expect]
    · exact le_rfl
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hsum (by unfold shortFactor; positivity)) _

theorem ground_change (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (hL : 2*Z.range < L) (ht : IsEvenTorusSize L)
    (hh : h ≤ torusSites d L) :
    |Z.F J L h - torusF d L (4/J) h| ≤ shortFactor d C₀ * J * h + ε * J * torusSites d L := by
  let H := tJOp (torusGraph d.toNat L) J
  have hf : torusF d L (4/J) h = groundEnergy H (sectorP d L h) := by
    rw [torusF,exchange_of_inverse]; rfl
  obtain ⟨ψ,hψ,h1,hfψ⟩ := exists_groundVector H _ (projected_nonzero d L h)
  obtain ⟨φ,hφ,h2,hfφ⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L h)
  have hadd (χ : Vec d L) : expect (Z.ham J L) χ = expect H χ + expect (Z.total L) χ := by
    rw [Perturbation.ham,expect,LinearMap.add_apply,inner_add_right,Complex.add_re]
    rfl
  have hv := variational (Z.ham J L) hψ h1
  rw [hadd] at hfφ hv
  rw [hf,Perturbation.F,abs_le]
  constructor
  · linarith only [hfφ,variational H hφ h2,(abs_le.mp (total_perturbation hA hj hc hL ht hh hφ h2)).1]
  · linarith only [hv,hfψ,(abs_le.mp (total_perturbation hA hj hc hL ht hh hψ h1)).2]

theorem excess_change (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (hL : 2*Z.range < L) (ht : IsEvenTorusSize L)
    (hh : h ≤ torusSites d L) :
    |Z.excess J L h - finiteEnergy d J L h| ≤
      (shortFactor d C₀ * holeDensity d L h + 2*ε) * J := by
  have h0 := abs_le.mp (ground_change hA hj hc hL ht (Nat.zero_le _))
  have hk := abs_le.mp (ground_change hA hj hc hL ht hh)
  have hn := torusSites_pos_real d (L := L)
  rw [Perturbation.excess,dite_eq_right (NeZero.ne L),finiteEnergy,dite_eq_right (NeZero.ne L),
    ← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
  unfold torusY HubbardCoexistence.excessY holeDensity
  rw [mul_right_comm _ J,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  push_cast at h0
  constructor <;> linarith only [hk.1,hk.2,h0.1,h0.2]

theorem infinite_change {e : ℝ → ℝ} (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (ht : HasLimit d (Z.excess J) e) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    |e δ - energy d J δ| ≤ (shortFactor d C₀ * δ + 2*ε) * J := by
  have hv := fun n => And.intro (side_size n) (rounded_le d hδ n)
  have hd := density_rounded d hδ.1
  have h1 := ht δ hδ side (rounded d δ) hv side_top hd
  have h2 := (thermodynamic d hj).1 δ hδ side (rounded d δ) hv side_top hd
  refine le_of_tendsto_of_tendsto (h1.sub h2).abs
    (((hd.const_mul (shortFactor d C₀)).add_const (2*ε)).mul_const J) ?_
  filter_upwards [side_top.eventually_gt_atTop (2*Z.range)] with n hn
  exact excess_change hA hj hc hn (hv n).1 (hv n).2

end FixedU
