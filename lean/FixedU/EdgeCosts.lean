-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Translate
public import FixedU.PriceZ
public import FixedU.Share
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ} {ψ : Vec d L}

def edgeStrip (r : ℕ) (A : SetOfSites d L) : SetOfSites d L :=
  A.filter fun x => ∃ y ∉ A, (torusGraph d.toNat L).dist x y ≤ r

def bondsAt (J : ℝ) (ψ : Vec d L) (S : SetOfSites d L) :=
  ∑ x : V d L, ∑ y : V d L, if ({x,y} : SetOfSites d L) = S then bond J ψ x y else 0

lemma bonds_exist {S : SetOfSites d L} (h : bondsAt J ψ S ≠ 0) :
    ∃ x y : V d L, (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S := by
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  unfold bond
  split_ifs <;> first | rfl | exact (hn x y (by assumption) (by assumption)).elim

lemma support_strip (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (Jr : 1 ≤ Z.range)
    {A S : SetOfSites d L} (h : crossing A S) (hn : terms Z J ψ S ≠ 0) :
    ¬ Disjoint S (edgeStrip (d := d) Z.range A) := by
  obtain ⟨x,hx,hxa⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp h.2
  refine Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hxa,y,hya,?_⟩⟩
  by_cases ht' : Z.term S = 0
  · have hb : bondsAt J ψ S ≠ 0 := by
      change expect (Z.term S) ψ + bondsAt J ψ S ≠ 0 at hn
      simpa [ht',expect] using hn
    obtain ⟨a,b,hab,rfl⟩ := bonds_exist hb
    have hne : x ≠ y := by rintro rfl; exact hya hxa
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    have hh : (torusGraph d.toNat L).Adj x y := by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact hab | exact hab.symm | contradiction
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hh]
    exact Jr
  exact supported_distance (term_range hA hL ht S ht') hx hy

lemma full_first_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hf : ψ ∈ sectorP d L 0) (S : SetOfSites d L) :
    Z.first S ψ = 0 :=
  ((hA.2.2 L hL ht).1 S).2.2.2.2.2 ψ hf.1
    (fun _ h x _ => Swap.filled_of_mem hf h x (Finset.mem_univ _))

lemma full_z_cost (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hf : ψ ∈ sectorP d L 0) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |expect (Z.term S) ψ| else 0) ≤ ε * J * ‖ψ‖^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (tail_moment hA hL ht x) (sq_nonneg ‖ψ‖))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [Perturbation.term,expect,LinearMap.add_apply,full_first_zero hA hL ht hf,zero_add]
    exact unit_cost (d := d) _ _
  · simp

def bondLimit (d : Dim) (J : ℝ) := (2*d.toNat : ℕ) * (13 * J)

lemma adj_sum (x : V d L) {C : ℝ} (hc : 0 ≤ C) :
    (∑ y : V d L, if (torusGraph d.toNat L).Adj x y then C else 0) ≤ (2*d.toNat : ℕ) * C := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (torus_degLe d.toNat L x)) hc

lemma bonds_cost (hj : 0 < J) (ψ : Vec d L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |bondsAt J ψ S| else 0) ≤ bondLimit d J * ‖ψ‖^2 := by
  let C := J/2 * (13 * ‖ψ‖^2)
  let f (u v : V d L) := if (torusGraph d.toNat L).Adj u v then C else 0
  have hc : 0 ≤ C := by unfold C; positivity
  have hn (u v : V d L) : 0 ≤ f u v := by unfold f; split <;> [exact hc;exact le_rfl]
  have hcost (u v : V d L) : |bond J ψ u v| ≤ f u v := by
    unfold bond f C
    split
    · rw [abs_mul,abs_neg, abs_of_pos (half_pos hj)]
      exact mul_le_mul_of_nonneg_left (singlet_cost u v ψ) (half_pos hj).le
    · simp
  let w (u v : V d L) := (if x = u then f u v else 0) + (if x = v then f u v else 0)
  have hw (u v : V d L) : 0 ≤ w u v := by
    unfold w; split_ifs <;> simp [hn]
  have each (S : SetOfSites d L) :
      (if x ∈ S then |bondsAt J ψ S| else 0) ≤
      ∑ u : V d L, ∑ v : V d L, if ({u,v} : SetOfSites d L) = S then w u v else 0 := by
    split
    · rename_i hx
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      split
      · rename_i h
        rw [← h,Finset.mem_insert,Finset.mem_singleton] at hx
        refine (hcost _ _).trans ?_
        unfold w
        rcases hx with h|h <;> rw [ite_eq_left h] <;> split <;> linarith [hn u v]
      · simp
    · refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      split <;> [exact hw _ _;exact le_rfl]
  have hsum : (∑ S : SetOfSites d L, ∑ u : V d L, ∑ v : V d L,
      if ({u,v} : SetOfSites d L) = S then w u v else 0) = ∑ u, ∑ v, w u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp
  apply (Finset.sum_le_sum (s := Finset.univ) (fun S _ => each S)).trans
  rw [hsum]
  have h1 : (∑ y, f x y) ≤ (2*d.toNat : ℕ) * C := adj_sum x hc
  have h2 : (∑ y, f y x) ≤ (2*d.toNat : ℕ) * C := by
    have he (y : V d L) : f y x = f x y := by
      unfold f; simp only [show (torusGraph d.toNat L).Adj y x ↔
        (torusGraph d.toNat L).Adj x y from SimpleGraph.adj_comm _ _ _]
    simp_rw [he]; exact h1
  unfold w
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if x = u then f u v else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold bondLimit
  unfold C at h1 h2
  linarith only [h1,h2]

end Spin

end FixedU
