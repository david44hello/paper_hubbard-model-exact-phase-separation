-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.EdgeCosts
public import FixedU.Effective
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys

namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ} {ψ : Vec d L}

def surfaceCostZ (d : Dim) (J ε : ℝ) := ε * J + bondLimit d J

lemma spin_site_bound (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hf : ψ ∈ sectorP d L 0) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |terms Z J ψ S| else 0) ≤ surfaceCostZ d J ε * ‖ψ‖^2 := by
  rw [surfaceCostZ,add_mul]
  apply le_trans _ (add_le_add (full_z_cost hA hL ht hf x) (bonds_cost hj ψ x))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · exact abs_add_le _ _
  · simp

lemma terms_empty (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (ψ : Vec d L) : terms Z J ψ ∅ = 0 := by
  have hz : Z.term (∅ : SetOfSites d L) = 0 := by
    by_contra hn
    obtain ⟨x⟩ := (term_range hA hL ht _ hn).2.nonempty
    exact Finset.notMem_empty x.val x.property
  simp [terms,hz,expect]

lemma spin_crossing (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hr : 1 ≤ Z.range)
    (hf : ψ ∈ sectorP d L 0) (A : SetOfSites d L) :
    crossingCost A (terms Z J ψ) ≤
      surfaceCostZ d J ε * ‖ψ‖^2 * (edgeStrip (d := d) Z.range A).card := by
  apply le_trans _ (touch_sum (edgeStrip (d := d) Z.range A) (fun S => |terms Z J ψ S|)
    _ (fun _ => abs_nonneg _) (fun x _ => spin_site_bound hA hL ht hj hf x))
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rename_i h
    by_cases hn : terms Z J ψ S = 0
    · simp [hn]
    · rw [ite_eq_right (support_strip hA hL ht hr h hn)]
  · split <;> [exact le_rfl; exact abs_nonneg _]

lemma mixture_crossing {ι : Type} [Fintype ι] (F : ι → Vec d L)
    (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hr : 1 ≤ Z.range)
    (hf : ∀ i, F i ∈ sectorP d L 0) (hm : ∑ i, ‖F i‖^2 = 1) (A : SetOfSites d L) :
    crossingCost A (fun S => ∑ i, terms Z J (F i) S) ≤
      surfaceCostZ d J ε * (edgeStrip (d := d) Z.range A).card := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => spin_crossing hA hL ht hj hr (hf i) A)
  rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one] at h
  apply le_trans _ h
  unfold crossingCost
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases he : crossing A S
  · simp only [he,ite_true]
    exact Finset.abs_sum_le_sum_abs _ _
  · simp [he]

lemma cut_comparison (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hr : 1 ≤ Z.range)
    (A : SetOfSites d L) (hp : ψ ∈ projectedSpace (V d L))
    (hψ : Perturbation.noVacancy (d := d) A ψ) (hu : ‖ψ‖ = 1)
    {φ : Vec d L} (hf : φ ∈ sectorP d L 0) (hφ : ‖φ‖ = 1) :
    Z.F J L 0 ≤ partValue A (terms Z J ψ) + (∑ x ∈ Aᶜ, share (terms Z J φ) x) +
      2 * surfaceCostZ d J ε * (edgeStrip (d := d) Z.range A).card := by
  obtain ⟨F,hF,hm,hi,ho⟩ := replace_region Z J A hp hψ hu hf hφ
  have hl : Z.F J L 0 ≤ ∑ S, ∑ i, terms Z J (F i) S := by
    rw [Finset.sum_comm]
    have hb := Finset.sum_le_sum (s := Finset.univ)
      fun i _ => lower_homogeneous (Z.ham J L) (hF i)
    rw [← Finset.mul_sum,hm,mul_one] at hb
    refine hb.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact (sum_terms Z J (hF i)).symm
  have h := cross_le_diff A (terms Z J ψ) (terms Z J φ) (fun S => ∑ i, terms Z J (F i) S)
    (terms_empty hA hL ht φ) hi ho
  have h1 := mixture_crossing F hA hL ht hj hr hF hm A
  have h2 := spin_crossing hA hL ht hj hr hf A
  rw [hφ,one_pow,mul_one] at h2
  linarith only [hl,h,h1,h2]
end Spin

end FixedU
