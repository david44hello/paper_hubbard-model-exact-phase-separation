-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripGeometry
public import ExactHubbard.SiteBounds
public import FixedU.Share
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

lemma inside_border {A : SetOfSites d L} {x y : V d L}
    (hx : x ∈ A) (hy : y ∉ A) (ha : (torusGraph d.toNat L).Adj x y) :
    x ∈ border (d := d) A := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_compl.mpr hy⟩,ha⟩,rfl⟩)

lemma border_compl (A : SetOfSites d L) : border (d := d) Aᶜ = border (d := d) A := by
  rw [border,border,compl_compl,Finset.union_comm]

/-- Every interaction that crosses the cut contains a boundary point. -/
lemma exits {A S : SetOfSites d L} {x y : ↥(S : Set (V d L))}
    (p : ((torusGraph d.toNat L).induce (S : Set (V d L))).Walk x y)
    (hx : x.val ∈ A) (hy : y.val ∉ A) : ¬ Disjoint S (border (d := d) A) := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y h p ih =>
    by_cases hz : z.val ∈ A
    · exact ih hz hy
    exact Finset.not_disjoint_iff.mpr ⟨x.val,x.property,inside_border hx hz h⟩

lemma touches_border (hA : Z.BoundsAt U C₀ ε L)
    {A S : SetOfSites d L} (h : crossing A S) (hne : Z.term L S ≠ 0) :
    ¬ Disjoint S (border (d := d) A) := by
  have hc : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected := by
    rw [Interaction.term,Pi.add_apply] at hne
    by_cases hs : restrict Z.short L S = 0
    · exact (hA.2.1.1 S).1 fun ht => hne (by rw [hs,ht,add_zero])
    · exact (hA.1.1 S).1 hs
  obtain ⟨x,hx,hxa⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp h.2
  obtain ⟨p,_⟩ := hc.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  exact exits (d := d) p hxa hya

lemma cross_cost (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (he : ε ≤ 1) (f : Ensemble d L) (A : SetOfSites d L) :
    crossingCost A (internal f Z U) ≤
      (shortFactor d C₀ + 1) * regionVol (d := d) U (border (d := d) A) := by
  let W (S : SetOfSites d L) := polaronR d U ^ 2 * onorm (d := d) (Z.term L S)
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hnn : ∀ S, 0 ≤ W S := fun _ => mul_nonneg (sq_nonneg _) (onorm_nonneg _)
  have hcost (x : V d L) : (∑ S, if x ∈ S then W S else 0) ≤
      polaronR d U^2 * ((shortFactor d C₀+1) * exchangeJ U) := by
    have h₁ := Full.site_add (restrict Z.short L) (restrict Z.tail L) x
    have hb : Full.siteMass (Z.term L) x ≤ (shortFactor d C₀+1) * exchangeJ U :=
      h₁.trans (by
        unfold Full.siteMass
        linarith only [Remove.short_moment hA hj hc x,Remove.long_moment hA x,
          mul_le_of_le_one_left hj.le he])
    simpa only [W,Full.siteMass,Finset.mul_sum,mul_ite,mul_zero] using
      mul_le_mul_of_nonneg_left hb (sq_nonneg (polaronR d U))
  have hsum := touch_sum (border (d := d) A) W _ hnn (fun x _ => hcost x)
  have heq : polaronR d U^2 * ((shortFactor d C₀+1) * exchangeJ U) * (border (d := d) A).card =
      (shortFactor d C₀ + 1) * regionVol (d := d) U (border (d := d) A) := by
    rw [regionVol,← scaled_volume d hu]; ring
  refine le_trans ?_ (hsum.trans_eq heq)
  apply Finset.sum_le_sum
  intro S _
  by_cases hs : crossing A S
  · rw [ite_eq_left hs]
    by_cases hz : Z.term L S = 0
    · rw [internal,hz,avg_zero,mul_zero,abs_zero]
      split <;> [exact le_rfl; exact hnn S]
    rw [ite_eq_right (touches_border hA hs hz),internal,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (avg_norm _ _) (sq_nonneg _)
  rw [ite_eq_right hs]
  split <;> [exact le_rfl; exact hnn S]

end ExactHubbard.Join
