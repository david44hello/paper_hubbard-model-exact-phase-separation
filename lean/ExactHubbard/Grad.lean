-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.GeneratorMotion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped Classical
namespace Grad
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L}
variable {χ : V d L → ℝ} {Δ : ℝ}

def VariesOn (χ : V d L → ℝ) (S : SetOfSites d L) (Δ : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ

omit [NeZero L] in
lemma path_cost (h : VariesOn (d := d) χ S Δ)
    {a b : ↥(S : Set (V d L))}
    (p : ((torusGraph d.toNat L).induce (S : Set (V d L))).Walk a b) :
    |χ a - χ b| ≤ p.length * Δ := by
  induction p with
  | nil => simp
  | @cons a c b hac p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    have he := h a a.property c c.property hac
    linarith only [ih,he,abs_sub_le (χ a) (χ c) (χ b)]

omit [NeZero L] in
lemma diam (h : VariesOn (d := d) χ S Δ) (hd : 0 ≤ Δ)
    (hc : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)
    {a b : V d L} (ha : a ∈ S) (hb : b ∈ S) :
    |χ a - χ b| ≤ S.card * Δ := by
  obtain ⟨p,hp⟩ := hc.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  have hl : p.length ≤ S.card := by simpa using hp.length_lt.le
  exact (path_cost h p).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hd)

def comm (A B : Op d L) := A*B-B*A

lemma single_charge (x : V d L) :
    chargeOp (d := d) {x} = 1 - siteNumber x := by
  simp [chargeOp,localVacancies,localDoublons,site_vacancy_balance (d := d)]

lemma cancel_constant (A : Op d L) (ho : OutsideCommute S A)
    (he : Commute A (localElectrons S)) (χ : V d L → ℝ) (z : ℝ) :
    comm (d := d) A (smoothCharge χ) =
      ∑ x ∈ S, ((z - χ x : ℝ) : ℂ) • comm (d := d) A (siteNumber x) := by
  have hz : (∑ x ∈ S, comm (d := d) A (siteNumber x)) = 0 := by
    unfold comm
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    exact sub_eq_zero.mpr he.eq
  have hs : comm (d := d) A (smoothCharge χ) =
      ∑ x : V d L, -(χ x:ℂ) • comm (d := d) A (siteNumber x) := by
    rw [comm,smoothCharge,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [single_charge (d := d),mul_smul_comm,smul_mul_assoc,← smul_sub,
      mul_sub,sub_mul,mul_one,one_mul,neg_smul,← smul_neg,comm]
    congr 1
    abel
  rw [hs,← Finset.sum_subset (Finset.subset_univ S)
    (f := fun x => -(χ x:ℂ) • comm (d := d) A (siteNumber x)) (by
      intro x _ hx
      simp [comm,(ho.siteNumber hx).eq])]
  simp only [Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hz,
    smul_zero,zero_sub,neg_smul,Finset.sum_neg_distrib]

lemma local_bound {A : Family d L} (ha : Local A) (S : SetOfSites d L)
    (h : VariesOn (d := d) χ S Δ) (hd : 0 ≤ Δ) :
    onorm (d := d) (comm (d := d) (A S) (smoothCharge χ)) ≤
      4 * Δ * ((S.card:ℝ)^2 * onorm (d := d) (A S)) := by
  by_cases he : A S = 0
  · simp [comm,onorm,he]
  have hc := (ha S).1 he
  obtain ⟨x⟩ := hc.nonempty
  rw [cancel_constant _ (ha S).2.1 (ha S).2.2 χ (χ x)]
  calc
    _ ≤ ∑ y ∈ S, onorm (d := d)
        (((χ x - χ y:ℝ):ℂ) • comm (d := d) (A S) (siteNumber y)) := by
          unfold onorm; rw [map_sum]; exact norm_sum_le _ _
    _ ≤ ∑ _y ∈ S, (S.card * Δ) * (4 * onorm (d := d) (A S)) := by
      refine Finset.sum_le_sum fun y hy => ?_
      unfold onorm
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (diam h hd hc x.property hy)
        (onorm_commutator_siteNumber_le (A S) y) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

lemma gradient (A : Family d L) (ha : Local A) {κ B : ℝ}
    (hw : weight κ A ≤ B) (hk : 0 < κ)
    (h : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ) (hd : 0 ≤ Δ) :
    onorm (d := d) (comm (d := d) (total A) (smoothCharge χ)) ≤
      4 * Δ * (24/κ^4 * B * (variationSet χ).card) := by
  let f := fun S : SetOfSites d L => (S.card:ℝ)^4 * onorm (d := d) (A S)
  have hf (S) : 0 ≤ f S := mul_nonneg (by positivity) (onorm_nonneg _)
  have ht := touch_sum (variationSet χ) f (24 / κ^4 * B) hf (fun x _ => fourth_moment hw hk x)
  have he : comm (d := d) (total A) (smoothCharge χ) =
      ∑ S, comm (d := d) (A S) (smoothCharge χ) := by
    unfold comm total; rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*Δ))
  rw [Finset.mul_sum]
  have hb : onorm (d := d) (∑ S, comm (d := d) (A S) (smoothCharge χ)) ≤
      ∑ S, onorm (d := d) (comm (d := d) (A S) (smoothCharge χ)) := by
    unfold onorm; rw [map_sum]; exact norm_sum_le _ _
  apply hb.trans
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rename_i hs
    have hz : VariesOn (d := d) χ S 0 := by
      intro x hx y _ hxy
      have he : χ y = χ x := by
        by_contra hn
        exact Finset.disjoint_left.mp hs hx (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,y,hxy,hn⟩)
      simp [he]
    simpa using local_bound ha S hz le_rfl
  · rename_i hs
    obtain ⟨x,hx,_⟩ := Finset.not_disjoint_iff.mp hs
    have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
    exact (local_bound ha S (fun x _ y _ => h x y) hd).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 4)) (onorm_nonneg _)) (by positivity))

end Grad

end ExactHubbard
