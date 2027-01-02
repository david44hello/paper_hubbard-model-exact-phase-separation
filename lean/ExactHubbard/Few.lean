-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalSum
public import ExactHubbard.Tilt
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
namespace Remove

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Interaction d} {U C₀ ε a₀ μ : ℝ}
variable {x : V d L} {ψ : Vec d L} {κ : V d L → ℝ}

def allowance (d : Dim) (C₀ : ℝ) :=
  2*d.toReal + 272*(d.toNat:ℝ) + 12*shortFactor d C₀ + 2

theorem local_inequality (hu : 4 ≤ U) (hc : 0 < C₀) (he : ε ∈ Set.Icc (0:ℝ) 1)
    (hZ : Z.BoundsAt U C₀ ε L) (hm : 0 ≤ μ) (hk : κ x ≤ U/4)
    (h : Minimizes Z U a₀ μ κ ψ) (hp : Peak (d := d) x ψ) :
    (3*U/4 - allowance d C₀) * expect (doubleOp x) ψ ≤
      2 * ε * exchangeJ U * ‖doubleOp x ψ‖ := by
  have hU : 0 < U := by linarith
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hj' : exchangeJ U ≤ 1 := (div_le_iff₀ hU).mpr (by linarith)
  have hg := region_gain h x hU hm
  have hs := short_cost hZ hj hc.le hp
  have ht := long_cost hZ x h.1
  have hd := doubleOp_expect_nonneg x ψ
  have hk' := mul_le_mul_of_nonneg_right hk hd
  have hf : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  have hz := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hf hj') hd
  have hl := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right he.1 hj').trans he.2) hd
  have hset : (Finset.univ : SetOfSites d L).powerset = Finset.univ := by ext; simp
  rw [regionOp,hset,Interaction.term] at hg
  simp only [Pi.add_apply,Finset.sum_add_distrib] at hg
  rw [change_add,change_add,change_add,change_scale,all_doubles] at hg
  unfold allowance
  linarith only [hg,hs,ht,hk',hz,hl,bonds_cost hu hp]

lemma amplitude_bound {z : ℝ} (hp : 0 < U) (hz : 0 ≤ z) (he : 0 ≤ ε)
    (h : U/2 * z^2 ≤ 2 * ε * exchangeJ U * z) :
    z^2 ≤ ε^2 * exchangeJ U ^ 4 := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hp
  have h' : z ≤ ε * exchangeJ U ^ 2 := by
    rcases hz.eq_or_lt with rfl|hz'
    · positivity
    apply le_of_mul_le_mul_right _ hz'
    apply le_of_mul_le_mul_left _ (half_pos hp)
    rw [← sq z]
    apply h.trans_eq
    unfold exchangeJ
    field_simp
    ring
  calc
    _ ≤ (ε * exchangeJ U ^ 2)^2 := pow_le_pow_left₀ hz h' 2
    _ = _ := by ring

/-- The maximum over sites is taken after minimizing in the presence
of the given nonuniform attractive potential. -/
theorem every_site (hu : 4 ≤ U) (hlarge : 4 * allowance d C₀ ≤ U)
    (hc : 0 < C₀) (he : ε ∈ Set.Icc (0:ℝ) 1) (hZ : Z.BoundsAt U C₀ ε L)
    (hm : 0 ≤ μ) (hk : ∀ x, κ x ≤ U/4) (h : Minimizes Z U a₀ μ κ ψ) :
    ∀ y : V d L, expect (doubleOp y) ψ ≤ ε^2 * exchangeJ U ^ 4 := by
  obtain ⟨x,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun y : V d L => expect (doubleOp y) ψ) Finset.univ_nonempty
  have hp : Peak (d := d) x ψ := fun y => hmax y (Finset.mem_univ _)
  intro y
  apply (hp y).trans
  have hineq := local_inequality hu hc he hZ hm (hk x) h hp
  have hpos := doubleOp_expect_nonneg x ψ
  rw [← norm_double]
  apply amplitude_bound (by linarith : 0 < U) (norm_nonneg _) he.1
  rw [norm_double]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hlarge]) hpos).trans hineq

theorem few (d : Dim) : FewLaw d := by
  intro C₀ C hc _
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4 * allowance d C₀)]
    with U hu hlarge
  intro ε he Z L inst _ hZ a₀ μ hm p hlo κ hk ψ hn
  obtain ⟨φ,hφ⟩ := exists_tilted Z U a₀ μ κ
  have hbound := every_site hu hlarge hc he hZ hm.1 (fun x => (hk x).2) hφ
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hbound x) (hk x).1
  rw [← Finset.sum_mul] at hsum
  have henergy : -p * volume d U L ≤ grand Z U a₀ μ Finset.univ 0 φ :=
    hlo.2 ⟨φ,hφ.1,rfl⟩
  apply le_trans _ (hφ.2 ψ hn)
  simp only [grand,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero] at henergy
  unfold grand cost
  linarith only [henergy,mul_le_mul_of_nonneg_left hsum (sq_nonneg (polaronR d U))]

/-- The density-matrix formulation for every finite ensemble. The
tilted ground vector is used only for the comparison. -/
theorem few_mixed (d : Dim) {C₀ : ℝ} (hc : 0 < C₀) {U : ℝ} (hu : 4 ≤ U)
    (hlarge : 4 * allowance d C₀ ≤ U) {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1)
    {Z : Interaction d} {L : ℕ} [NeZero L] (hZ : Z.BoundsAt U C₀ ε L)
    {a₀ μ p : ℝ} (hm : 0 ≤ μ) (hlo : Lowest Z U a₀ μ L p)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) (f : Ensemble d L) :
    -p * volume d U L - cost (d := d) U ε κ Finset.univ ≤
      f.energy Z U a₀ μ Finset.univ κ := by
  obtain ⟨φ,hφ⟩ := exists_tilted Z U a₀ μ κ
  have hbound := every_site hu hlarge hc he hZ hm (fun x => (hk x).2) hφ
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hbound x) (hk x).1
  rw [← Finset.sum_mul] at hsum
  have henergy : -p * volume d U L ≤ grand Z U a₀ μ Finset.univ 0 φ :=
    hlo.2 ⟨φ,hφ.1,rfl⟩
  have hmix := Finset.sum_le_sum (s := Finset.univ) fun i _ => homogeneous hφ (f.v i)
  rw [← Finset.sum_mul, f.unit,one_mul] at hmix
  apply le_trans _ hmix
  simp only [grand,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero] at henergy
  unfold grand cost
  linarith only [henergy,mul_le_mul_of_nonneg_left hsum (sq_nonneg (polaronR d U))]

end Remove

theorem lemma_3_1_proved : lemma_3_1 := Remove.few

end ExactHubbard
