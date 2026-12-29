-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JoinedAverage
public import FixedU.GaugeMove
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}
  {ψ : Vec d L} {g : TJConf (V d L) → ℝ}
  {u : V d L → Occupation d L → ℝ}

lemma mean_in_region (A : Region d L) (f : V d L → ℝ) :
    (Outside.unifSiteLaw d L).mean (fun t => ∑ x ∈ A, f (t+x)) =
      A.card / (torusSites d L : ℝ) * ∑ x, f x := by
  have he (x : V d L) : (∑ t, f (t+x)) = ∑ t, f t := Equiv.sum_comp (Equiv.addRight x) f
  unfold Law.mean Outside.unifSiteLaw
  dsimp only
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [he,Finset.sum_const,nsmul_eq_mul]
  ring

def rowCost (f : TJConf (V d L) → ℂ) (x : V d L) : ℝ :=
  ∑ y, if (torusGraph d.toNat L).Adj x y then ordCost (stdSign _) x y f else 0

theorem rowCost_ge (f : TJConf (V d L) → ℂ) (I : Region d L) :
    kinetic d I f ≤ ∑ x ∈ I, rowCost (d := d) f x := by
  rw [kinetic,bonds,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
  split
  · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  · exact le_rfl

lemma occ_singletons (I : Region d L) (f : TJConf (V d L) → ℂ) :
    occupation d I f = ∑ x ∈ I, occupation d {x} f := by
  unfold occupation
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_mul,Finset.inter_comm]
  congr 1
  have he (x : V d L) : ((holes η ∩ {x}).card:ℝ) = if x ∈ holes η then 1 else 0 := by
    rw [Finset.inter_comm]
    by_cases hx : x ∈ holes η <;> simp [hx]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2

lemma move_row (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {t : V d L} {v : Occupation d L → ℝ} (hv : shiftSigns (d := d) t v)
    (hp : ψ ∈ projectedSpace (V d L)) (x : V d L) :
    rowCost (d := d) (LocalGauge.gauged g (pull (shiftO (d := d) t) v ψ)) x =
      rowCost (d := d) (LocalGauge.gauged g ψ) (t+x) := by
  unfold rowCost
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  simp only [add_left_app (d := d),he]
  split
  · exact translate_ordCost hg hv hp (by assumption)
  · exact rfl

lemma mean_kinetic (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      kinetic d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ))) ≤
      A.card / (torusSites d L:ℝ) * kinetic d Finset.univ (LocalGauge.gauged g ψ) := by
  rw [kinetic_univ]
  refine le_trans ?_ (mean_in_region A (rowCost (d := d) (LocalGauge.gauged g ψ))).le
  exact Law.mean_le _ fun t _ => (rowCost_ge _ A).trans_eq
    (Finset.sum_congr rfl fun x _ => move_row hg (hu t) hp x)

lemma mean_occupation (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      occupation d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ))) =
      A.card / (torusSites d L:ℝ) * occupation d Finset.univ (LocalGauge.gauged g ψ) := by
  rw [occ_singletons Finset.univ]
  refine Eq.trans ?_ (mean_in_region A (fun x => occupation d {x} (LocalGauge.gauged g ψ)))
  congr 1
  funext t
  rw [occ_singletons]
  exact Finset.sum_congr rfl fun x _ => translate_vacancy hg (hu t) hp x

lemma fraction_vol (A : Region d L) (R : ℝ) :
    A.card / (torusSites d L : ℝ) * vol d R (Finset.univ : Region d L) = vol d R A := by
  have hn := torusSites_pos_real d (L := L)
  rw [vol,vol,Finset.card_univ,card_site,← show torusSites d L = L ^ d.toNat from rfl,
    ← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

end Spin
end FixedU
