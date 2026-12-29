-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Incidence
public import FixedU.Neighborhood
public import FixedU.VacancyCost
public import WeakExchange.Bounds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys Finset
open scoped InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d}
variable {J ε C₀ : ℝ}

def shortFactor (d : Dim) (C₀ : ℝ) : ℝ :=
  (2:ℝ)^(1 + 2*d.toNat + 2*d.toNat * (2*d.toNat)) * C₀

def expandTwo (A : SetOfSites d L) : SetOfSites d L :=
  A.biUnion (twoStep (torusGraph d.toNat L))

lemma first_local (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (S : SetOfSites d L) (hn : Z.first S ≠ 0)
    {x : V d L} (hx : x ∈ S) : S ⊆ twoStep (torusGraph d.toNat L) x := by
  obtain ⟨hs,hc⟩ := ((hA.2.2 L hL ht).1 S).2.2.1 hn
  exact connected_small _ (hs.trans (min_le_left _ _)) hc hx

theorem short_moment (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.first S) else 0) ≤
      shortFactor d C₀ * J := by
  let B := twoStep (torusGraph d.toNat L) x
  have hB := two_step_card (torusGraph d.toNat L) (torus_degree_cap d L) x
  have hC := mul_nonneg hc hj.le
  calc
    _ ≤ ∑ S : SetOfSites d L, if S ∈ B.powerset then C₀*J else 0 := by
      refine sum_le_sum fun S _ => ?_
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        split
        · exact ((hA.2.2 L hL ht).1 S).2.2.2.2.1
        · rename_i hf
          have hz : Z.first S = 0 := by
            by_contra hne
            exact hf (mem_powerset.mpr (first_local hA hL ht S hne hx))
          simp [hz,onorm]
      · simp only [ite_eq_right hx]
        split <;> [exact hC; exact le_rfl]
    _ = (2:ℝ)^B.card * (C₀*J) := by
      have eq : univ.filter (fun S : SetOfSites d L => S ∈ B.powerset) = B.powerset := by
        ext S; simp only [mem_filter,mem_univ,true_and]
      rw [← sum_filter, eq, sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ _ := by
      unfold shortFactor
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hB) hC

theorem tail_moment (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.rest S) else 0) ≤ ε * J := by
  apply le_trans _ ((hA.2.2 L hL ht).2 x)
  refine sum_le_sum fun S _ => ?_
  split
  · rename_i hx
    have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)
  · exact le_rfl

theorem zbound_unscaled (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (A : SetOfSites d L)
    (ψ : Vec d L) (hp : ψ ∈ projectedSpace (V d L)) (h1 : ‖ψ‖ = 1) :
    (∑ S : SetOfSites d L, if Disjoint S A then 0 else |expect (Z.term S) ψ|) ≤
      shortFactor d C₀ * J * (∑ x ∈ expandTwo (d := d) A, vacancyMean (d := d) ψ x) +
      ε * J * A.card := by
  let E := expandTwo (d := d) A
  let f (S : SetOfSites d L) := onorm (d := d) (Z.first S)
  let g (S : SetOfSites d L) := onorm (d := d) (Z.rest S)
  have hs := short_sum A E f (vacancyMean (d := d) ψ) (shortFactor d C₀ * J)
    (fun _ => norm_nonneg _) (vacancy_nonneg ψ)
    (by
      intro S hS hn
      obtain ⟨x,hx,ha⟩ := not_disjoint_iff.mp hS
      have hne : Z.first S ≠ 0 := fun hz => hn (by simp [f,onorm,hz])
      exact fun y hy => mem_biUnion.mpr ⟨x,ha,first_local hA hL ht S hne hx hy⟩)
    (fun x _ => short_moment hA hL ht hj hc x)
  have htail := touch_sum A g (ε*J) (fun _ => norm_nonneg _) (fun x _ => tail_moment hA hL ht x)
  refine le_trans ?_ (add_le_add hs htail)
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · simp
  have hS := (hA.2.2 L hL ht).1 S
  have hx := cost_vacancy (d := d) S (Z.first S) hS.1 hS.2.2.2.2.2 ψ hp
  have hy := unit_cost (d := d) (Z.rest S) ψ
  rw [h1,one_pow,mul_one] at hy
  rw [Perturbation.term,HubbardCoexistence.expect,LinearMap.add_apply,inner_add_right,Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- Lemma 3.1 in the scaled units of the contour argument. -/
theorem zbound (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (A : SetOfSites d L)
    (ψ : Vec d L) (hp : ψ ∈ projectedSpace (V d L)) (h1 : ‖ψ‖ = 1) :
    let R := polaronR d (4/J)
    R^2 * (∑ S : SetOfSites d L, if Disjoint S A then 0 else |expect (Z.term S) ψ|) ≤
      shortFactor d C₀ * R^(-d.toReal) * (∑ x ∈ expandTwo (d := d) A, vacancyMean (d := d) ψ x) +
      ε * (R^(-d.toReal) * A.card) := by
  dsimp only
  have he : polaronR d (4/J)^2 * J = polaronR d (4/J)^(-d.toReal) := by
    rw [length_sq d hj,length_vol d hj,inv_mul_eq_div,div_eq_iff (by positivity),mul_comm]
    exact (scale_product d hj).symm
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (zbound_unscaled hA hL ht hj hc A ψ hp h1) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end FixedU
