-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NoPair
public import FixedU.ZPackBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S T F : SetOfSites d L}
  {ψ : Vec d L}

lemma cross_zero (h3 : S.card = 3) (ht : T ∪ F = S)
    (hp : ψ ∈ projectedSpace (V d L)) (hs : Perturbation.noVacancy (d := d) S ψ) :
    (plus T * minus F - minus F * plus T) ψ = 0 := by
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    minus_projected hp,map_zero,zero_sub,neg_eq_zero]
  by_cases hT : 2 < T.card
  · simp [plus_large hT]
  by_cases hF : 2 < F.card
  · simp [minus_large hF]
  have hns : ¬ F ⊆ T := by
    intro h
    rw [Finset.union_eq_left.mpr h] at ht
    exact hT (ht ▸ (by omega : 2 < S.card))
  obtain ⟨x,hx,hxt⟩ := Finset.not_subset.mp hns
  have hxS : x ∈ S := ht ▸ Finset.mem_union_right T hx
  exact minus_single (not_lt.mp hF) hx (single_preserved (single_of_saturated hp hs hxS) hxt)

theorem three_zero (U : ℝ) (h3 : S.card = 3)
    (hp : ψ ∈ projectedSpace (V d L)) (hs : Perturbation.noVacancy (d := d) S ψ) :
    compress (d := d) (second d L U S) ψ = 0 := by
  have hz : bracket plus minus S ψ = 0 := by
    rw [bracket,LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i h
      exact cross_zero h3 h.1 hp hs
    · rfl
  rw [compress,Module.End.mul_apply,Module.End.mul_apply,projectionOp_eq_self hp,second,
    Pi.add_apply,Pi.smul_apply,(zero_large (by omega : 2 < S.card)).1,zero_add,
    LinearMap.smul_apply,hz,smul_zero,map_zero]

lemma sum_bound {ι : Type} (s : Finset ι) (f : ι → Op d L) {C : ℝ}
    (h : ∀ i ∈ s, onorm (d := d) (f i) ≤ C) :
    onorm (d := d) (∑ i ∈ s, f i) ≤ s.card * C := by
  have ha : onorm (d := d) (∑ i ∈ s, f i) ≤ ∑ i ∈ s, onorm (d := d) (f i) := by
    unfold onorm
    rw [map_sum]
    exact norm_sum_le _ _
  exact ha.trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma prod_bound {A B : Op d L} {a b : ℝ}
    (ha : onorm (d := d) A ≤ a) (hb : onorm (d := d) B ≤ b) :
    onorm (d := d) (A * B) ≤ a*b :=
  (onorm_mul_le _ _).trans (mul_le_mul ha hb (onorm_nonneg _) ((onorm_nonneg _).trans ha))

lemma bilinear_bound (x y : V d L) (σ : Fin 2) :
    onorm (d := d) (create (x,σ) * annihilate (y,σ) + create (y,σ) * annihilate (x,σ)) ≤ 2 :=
  (onorm_add_le _ _).trans ((add_le_add
    (prod_bound (onorm_create_le _) (onorm_annihilate_le _))
    (prod_bound (onorm_create_le _) (onorm_annihilate_le _))).trans_eq (by norm_num))

lemma hopping_bound (S : SetOfSites d L) : onorm (d := d) (hops S) ≤ 8 := by
  by_cases h : 2 < S.card
  · simp [(zero_large h).2,onorm]
  have h2 : (S.card:ℝ) ≤ 2 := by exact_mod_cast not_lt.mp h
  unfold hops
  have he (A : Op d L) :
      onorm (d := d) (((1/2:ℝ):ℂ) • A) = 1/2 * onorm (d := d) A := by
    unfold onorm
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  rw [he]
  apply le_trans (b := 1/2 * ((S.card:ℝ) * ((S.card:ℝ)*4)))
  · refine mul_le_mul_of_nonneg_left (sum_bound _ _ fun x _ => sum_bound _ _ fun y _ => ?_)
      (by norm_num)
    split
    · rw [show ∀ A : Op d L, onorm (d := d) (-A) = onorm (d := d) A from
        fun A => by unfold onorm; rw [map_neg,norm_neg]]
      exact (sum_bound _ _ fun σ _ => bilinear_bound x y σ).trans_eq (by norm_num)
    · simp [onorm]
  · nlinarith [mul_le_mul h2 h2 (Nat.cast_nonneg _) (by norm_num)]

lemma proj_bound (S : SetOfSites d L) (k : ℕ) :
    onorm (d := d) (localDoublonProj (d := d) S k) ≤ 1 := by
  apply onorm_le_of_bound _ zero_le_one
  intro ψ
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [localDoublonProj_apply]
  split <;> simp

lemma plus_bound (S : SetOfSites d L) : onorm (d := d) (plus S) ≤ 16 := by
  by_cases h : 2 < S.card
  · simp [plus_large h,onorm]
  have h2 : (S.card:ℝ) ≤ 2 := by exact_mod_cast not_lt.mp h
  unfold plus
  refine (sum_bound _ _ fun j _ => prod_bound (prod_bound (proj_bound S (j+1))
    (hopping_bound S)) (proj_bound S j)).trans ?_
  rw [Finset.card_range]
  linarith

lemma minus_bound (S : SetOfSites d L) : onorm (d := d) (minus S) ≤ 16 := by
  unfold minus onorm
  rw [LinearMap.adjoint_toContinuousLinearMap,LinearIsometryEquiv.norm_map]
  exact plus_bound S

end BeforeCut

end FixedU
