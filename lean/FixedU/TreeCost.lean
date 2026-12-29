-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReadCost
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {L q k M h : ℕ} [NeZero L] {J b : ℝ} {ψ : Vec d L}

def readZ (Z : Perturbation d) (ψ : Vec d L) (β θ : SetOfSites d L → ℝ) : ℝ :=
  ∑ X, θ (vacant (d := d) X)^2 * (‖ψ X‖^2 * angleCost Z β (vacant (d := d) X))

theorem full_tree (Z : Perturbation d) (ht : IsEvenTorusSize L) (hp : ψ ∈ sectorP d L h)
    (J m : ℝ) (T : LabelTree (SetOfSites d L)) :
    T.leaves (fun θ => grandZ Z J m h (maskHoles (d := d) θ ψ)) (fun _ => 1) ≤
    grandZ Z J m h ψ + T.nodes (readZ Z ψ) (fun _ => 1) := by
  have hs (β θ : SetOfSites d L → ℝ) :
      grandZ Z J m h (maskHoles (d := d) (fun x => Real.cos (β x) * θ x) ψ) +
      grandZ Z J m h (maskHoles (d := d) (fun x => Real.sin (β x) * θ x) ψ) ≤
      grandZ Z J m h (maskHoles (d := d) θ ψ) + readZ Z ψ β θ := by
    have h1 := one_read Z ht (mask_sector hp θ) J m β
    rw [mask_twice,mask_twice] at h1
    refine h1.trans_eq (congrArg (grandZ Z J m h (maskHoles (d := d) θ ψ) + ·) ?_)
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [maskHoles,WithLp.ofLp_toLp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have h0 := T.iterate (fun θ => grandZ Z J m h (maskHoles (d := d) θ ψ)) (readZ Z ψ) hs
    (fun _ => 1)
  rwa [mask_one] at h0

def pathCost (Z : Perturbation d) (e : PathEntry d L) (X : SetOfSites d L) :=
  (e.2.2.map fun p => angleCost Z p.2 X).sum

def pathExtra (Z : Perturbation d) (e : PathEntry d L) (X : SetOfSites d L) :=
  (e.2.2.map fun p => totalPrice Z X p.2).sum

theorem path_split (Z : Perturbation d) (e : PathEntry d L) (X : SetOfSites d L) :
    pathCost Z e X = pathHops e X / 2 + 2 * pathExtra Z e X := by
  unfold pathCost pathHops pathExtra
  generalize e.2.2 = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold angleCost
    ring

theorem nodes_eq (Z : Perturbation d) (ψ : Vec d L) (D : Grid d L q) (J b : ℝ) (M k : ℕ) :
    let E := D.entries J b M k
    (D.planTree J b M k).toLabelTree.nodes (readZ Z ψ) (fun _ => 1) =
      ∑ i, ∑ X, ‖(readingOf D J b M k).leaf ψ i X‖^2 * pathCost Z (E.get i) (vacant (d := d) X) := by
  intro E
  let K := fun β (X : Occupation d L) => ‖ψ X‖^2 * angleCost Z β (vacant (d := d) X)
  unfold readZ
  rw [PlanTree.nodes_eq_sum_leavesOf _ (vacant (d := d)) K, sum_get_list]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => ?_
  let e := E.get i
  change e.1 (vacant (d := d) X)^2 * (e.2.2.map fun p => K p.2 X).sum =
    ‖maskHoles (d := d) e.1 ψ X‖^2 * pathCost Z e (vacant (d := d) X)
  simp only [maskHoles,WithLp.ofLp_toLp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,K,pathCost,List.sum_map_mul_left]
  ring

def PathEstimate (Z : Perturbation d) (D : Grid d L q) (J b c a : ℝ) (M k : ℕ) : Prop :=
  ∀ e ∈ D.entries J b M k, ∀ X, e.1 X ≠ 0 →
    pathCost Z e X ≤ c * D.pay J e.2.1.u X + a * torusSites d L

theorem chain_at (Z : Perturbation d) (D : Grid d L q) (J b m c a : ℝ) (M k : ℕ)
    (ht : IsEvenTorusSize L) (he : PathEstimate Z D J b c a M k) :
    ChainAt Z J m c a (readingOf D J b M k) := by
  intro h _ ψ hp
  let r := readingOf D J b M k
  let E := D.entries J b M k
  have H := full_tree Z ht hp J m (D.planTree J b M k).toLabelTree
  rw [← PlanTree.sum_leavesOf, sum_get_list, nodes_eq] at H
  have hleaf (i : Fin r.count) :
      (∑ X, ‖r.leaf ψ i X‖^2 * pathCost Z (E.get i) (vacant (d := d) X)) ≤
      c * r.pay J i (r.leaf ψ i) + a * torusSites d L * ‖r.leaf ψ i‖^2 := by
    rw [Reading.pay,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hn : (E.get i).1 (vacant (d := d) X) = 0
    · have hz : r.leaf ψ i X = 0 := by
        change (((E.get i).1 (vacant (d := d) X) : ℝ) : ℂ) * ψ X = 0
        rw [hn, Complex.ofReal_zero,zero_mul]
      simp [hz]
    have hc := he _ (List.get_mem E i) _ hn
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq ?_
    change _ = c * (‖r.leaf ψ i X‖^2 * D.pay J (E.get i).2.1.u (vacant (d := d) X)) + _
    ring
  have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => hleaf i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum, r.sum_mass] at htot
  change (∑ i, grandZ Z J m h (r.leaf ψ i)) ≤ grandZ Z J m h ψ +
    (∑ i, ∑ X, ‖r.leaf ψ i X‖^2 * pathCost Z (E.get i) (vacant (d := d) X)) at H
  change (∑ i, grandZ Z J m h (r.leaf ψ i)) - c*r.avgPay J ψ ≤ _
  unfold Reading.avgPay
  linarith only [H,htot]

end FixedU
