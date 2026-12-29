-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RemovalLocal
public import FixedU.Potential
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

private lemma jwSign_insert_of_notMem {a b : V d L × Fin 2} {X : Occupation d L} (ha : a ∉ X) :
    jwSign b (insert a X) = orbSign a b * jwSign b X := by
  unfold jwSign
  exact Finset.prod_insert ha

private lemma orbSign_anti {a b : V d L × Fin 2} (hab : a ≠ b) :
    orbSign b a = -orbSign a b :=
  (stdSign (V d L × Fin 2)).anti a b hab

private lemma orbSign_mul_self (a b : V d L × Fin 2) :
    orbSign a b * orbSign a b = 1 :=
  (stdSign (V d L × Fin 2)).sq_one a b

/-- Canonical anticommutation `{c_a, c_b} = 0` for distinct orbitals. -/
theorem annihilate_anticomm {a b : V d L × Fin 2} (hab : a ≠ b) :
    (annihilate a * annihilate b : Op d L) = -(annihilate b * annihilate a) := by
  apply LinearMap.ext
  intro ψ
  ext X
  change annihilate a (annihilate b ψ) X = -(annihilate b (annihilate a ψ) X)
  rw [annihilate_apply a (annihilate b ψ) X, annihilate_apply b (annihilate a ψ) X]
  by_cases ha : a ∈ X
  · by_cases hb : b ∈ X
    · rw [ite_eq_left ha, ite_eq_left hb, neg_zero]
    · rw [ite_eq_left ha, ite_eq_right hb, annihilate_apply,
        ite_eq_left (Finset.mem_insert_of_mem ha), mul_zero, neg_zero]
  · by_cases hb : b ∈ X
    · rw [ite_eq_right ha, ite_eq_left hb, annihilate_apply,
        ite_eq_left (Finset.mem_insert_of_mem hb), mul_zero, neg_zero]
    · have hb' : b ∉ insert a X := by simp [hab.symm, hb]
      have ha' : a ∉ insert b X := by simp [hab, ha]
      rw [ite_eq_right ha, ite_eq_right hb, annihilate_apply, annihilate_apply,
        ite_eq_right hb', ite_eq_right ha', Finset.insert_comm a b X,
        jwSign_insert_of_notMem ha, jwSign_insert_of_notMem hb, orbSign_anti hab]
      push_cast
      ring

/-- Canonical anticommutation `{c†_a, c†_b} = 0` for distinct orbitals. -/
theorem create_anticomm {a b : V d L × Fin 2} (hab : a ≠ b) :
    (create a * create b : Op d L) = -(create b * create a) := by
  have h := congrArg star (annihilate_anticomm (d := d) hab.symm)
  unfold create
  simpa only [star_mul, star_neg, LinearMap.star_eq_adjoint] using h

/-- Canonical anticommutation `{c†_a, c_b} = 0` for distinct orbitals. -/
theorem create_annihilate_anticomm {a b : V d L × Fin 2} (hab : a ≠ b) :
    (create a * annihilate b : Op d L) = -(annihilate b * create a) := by
  apply LinearMap.ext
  intro ψ
  ext X
  change create a (annihilate b ψ) X = -(annihilate b (create a ψ) X)
  rw [create_apply a (annihilate b ψ) X, annihilate_apply b (create a ψ) X]
  by_cases ha : a ∈ X
  · by_cases hb : b ∈ X
    · have hb' : b ∈ X.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [ite_eq_left ha, ite_eq_left hb, annihilate_apply, ite_eq_left hb', mul_zero, neg_zero]
    · have hb' : b ∉ X.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      have ha' : a ∈ insert b X := Finset.mem_insert_of_mem ha
      have her : (insert b X).erase a = insert b (X.erase a) :=
        Finset.erase_insert_of_ne hab.symm
      rw [ite_eq_left ha, ite_eq_right hb, annihilate_apply, ite_eq_right hb',
        create_apply, ite_eq_left ha', her]
      have hjwX : jwSign b X = orbSign a b * jwSign b (X.erase a) := by
        conv_lhs => rw [← Finset.insert_erase ha]
        exact jwSign_insert_of_notMem (Finset.notMem_erase a X)
      rw [hjwX, jwSign_insert_of_notMem hb', orbSign_anti hab]
      have hsq : (orbSign a b : ℂ) * (orbSign a b : ℂ) = 1 := by
        exact_mod_cast orbSign_mul_self a b
      push_cast
      linear_combination
        -((jwSign a (X.erase a) : ℂ) * (jwSign b (X.erase a) : ℂ) *
          ψ (insert b (X.erase a))) * hsq
  · by_cases hb : b ∈ X
    · rw [ite_eq_right ha, ite_eq_left hb, neg_zero]
    · have ha' : a ∉ insert b X := by simp [hab, ha]
      rw [ite_eq_right ha, ite_eq_right hb, create_apply, ite_eq_right ha', mul_zero, neg_zero]

namespace OutsideCommute
variable {S : SetOfSites d L} {A B : Op d L}

theorem generator {a b : V d L × Fin 2} (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    OutsideCommute S (create a * annihilate b) := by
  intro x hx σ
  have hxa : (x, σ) ≠ a := fun h => hx (by simpa [← h] using ha)
  have hxb : (x, σ) ≠ b := fun h => hx (by simpa [← h] using hb)
  constructor
  · show (create a * annihilate b) * annihilate (x, σ) =
      annihilate (x, σ) * (create a * annihilate b)
    rw [mul_assoc, annihilate_anticomm hxb.symm, mul_neg, ← mul_assoc,
      create_annihilate_anticomm hxa.symm, neg_mul, neg_neg, mul_assoc]
  · show (create a * annihilate b) * create (x, σ) =
      create (x, σ) * (create a * annihilate b)
    have hbx : annihilate b * create (x, σ) = -(create (x, σ) * annihilate b) := by
      rw [create_annihilate_anticomm hxb, neg_neg]
    rw [mul_assoc, hbx, mul_neg, ← mul_assoc, create_anticomm hxa.symm,
      neg_mul, neg_neg, mul_assoc]

theorem zero (S : SetOfSites d L) : OutsideCommute S (0 : Op d L) :=
  fun _ _ _ => ⟨Commute.zero_left _, Commute.zero_left _⟩

theorem one (S : SetOfSites d L) : OutsideCommute S (1 : Op d L) :=
  fun _ _ _ => ⟨Commute.one_left _, Commute.one_left _⟩

theorem add (ha : OutsideCommute S A) (hb : OutsideCommute S B) :
    OutsideCommute S (A + B) :=
  fun x hx σ => ⟨(ha x hx σ).1.add_left (hb x hx σ).1, (ha x hx σ).2.add_left (hb x hx σ).2⟩

theorem sub (ha : OutsideCommute S A) (hb : OutsideCommute S B) :
    OutsideCommute S (A - B) :=
  fun x hx σ => ⟨(ha x hx σ).1.sub_left (hb x hx σ).1, (ha x hx σ).2.sub_left (hb x hx σ).2⟩

theorem neg (ha : OutsideCommute S A) : OutsideCommute S (-A) :=
  fun x hx σ => ⟨(ha x hx σ).1.neg_left, (ha x hx σ).2.neg_left⟩

theorem mul (ha : OutsideCommute S A) (hb : OutsideCommute S B) :
    OutsideCommute S (A * B) :=
  fun x hx σ => ⟨(ha x hx σ).1.mul_left (hb x hx σ).1, (ha x hx σ).2.mul_left (hb x hx σ).2⟩

theorem smul (ha : OutsideCommute S A) (c : ℂ) : OutsideCommute S (c • A) :=
  fun x hx σ => ⟨(ha x hx σ).1.smul_left c, (ha x hx σ).2.smul_left c⟩

theorem adjoint (ha : OutsideCommute S A) : OutsideCommute S (LinearMap.adjoint A) := by
  intro x hx σ
  constructor
  · have h := congrArg star (ha x hx σ).2.eq
    rw [star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
      create, LinearMap.adjoint_adjoint] at h
    exact h.symm
  · have h := congrArg star (ha x hx σ).1.eq
    rw [star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint] at h
    exact h.symm

theorem list_prod (l : List (Op d L)) (h : ∀ T ∈ l, OutsideCommute S T) :
    OutsideCommute S l.prod := by
  induction l with
  | nil => exact one S
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

theorem list_sum (l : List (Op d L)) (h : ∀ T ∈ l, OutsideCommute S T) :
    OutsideCommute S l.sum := by
  induction l with
  | nil => exact zero S
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem realization {T : Finset (Offset d)} (x : V d L) (p : PolynomialOn d T)
    (h : T.image (place (d := d) x) = S) :
    OutsideCommute S (realize (d := d) x p) := by
  unfold realize
  dsimp only
  apply list_sum
  intro A hA
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hA
  apply smul
  apply list_prod
  intro B hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
  apply generator
  · rw [← h]; exact Finset.mem_image_of_mem _ i.1.1.property
  · rw [← h]; exact Finset.mem_image_of_mem _ i.2.1.property

theorem of_recipe (S : SetOfSites d L) (P : Recipe d) :
    OutsideCommute S (localTerm P S) := by
  unfold localTerm
  apply list_sum
  intro A hA
  obtain ⟨sh, _, rfl⟩ := List.mem_map.mp hA
  generalize (Finset.univ : Finset (V d L)) = F
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero S
  | @insert x F hnot ih =>
    rw [Finset.sum_insert hnot]
    refine add ?_ ih
    split
    · exact realization x sh.words (by assumption)
    · exact zero S

end OutsideCommute

lemma siteNumber_isSymmetric (x : V d L) : (siteNumber x : Op d L).IsSymmetric := by
  intro ψ χ
  simp only [PiLp.inner_apply, siteNumber_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold siteOcc
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;> by_cases h1 : (x, (1 : Fin 2)) ∈ X
  · simp [h0, h1]; ring
  · simp [h0, h1]
  · simp [h0, h1]
  · simp [h0, h1]

lemma localElectrons_isSymmetric (S : SetOfSites d L) :
    (localElectrons S).IsSymmetric :=
  LinearMap.isSymmetric_sum S fun x _ => siteNumber_isSymmetric x

theorem commute_localElectrons_bilinear {S : SetOfSites d L} {a b : V d L × Fin 2}
    (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    Commute (create a * annihilate b) (localElectrons S) := by
  apply LinearMap.ext
  intro ψ
  ext X
  change (create a * annihilate b) (localElectrons S ψ) X =
    localElectrons S ((create a * annihilate b) ψ) X
  rw [localElectrons_apply]
  by_cases hab : a = b
  · subst b
    rw [create_annihilate_self_apply, localElectrons_apply, create_annihilate_self_apply]
    split_ifs <;> simp
  · rw [create_annihilate_apply hab, create_annihilate_apply hab]
    by_cases h : a ∈ X ∧ b ∉ X
    · rw [ite_eq_left h, ite_eq_left h, localElectrons_apply]
      have hcard : ((hopTo b a X).filter fun p => p.1 ∈ S).card =
          (X.filter fun p => p.1 ∈ S).card := by
        unfold hopTo
        rw [Finset.filter_insert, ite_eq_left hb, Finset.filter_erase]
        have hnb : b ∉ (X.filter fun p => p.1 ∈ S).erase a :=
          fun hm => h.2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
        have hma : a ∈ X.filter fun p => p.1 ∈ S := Finset.mem_filter.mpr ⟨h.1, ha⟩
        rw [Finset.card_insert_of_notMem hnb, Finset.card_erase_add_one hma]
      rw [hcard]
      ring
    · simp [h]

private lemma commute_list_prod_left {M : Op d L} (l : List (Op d L))
    (h : ∀ T ∈ l, Commute T M) : Commute l.prod M := by
  induction l with
  | nil => exact Commute.one_left M
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_left (ih fun b hb => h b (by simp [hb]))

private lemma commute_list_sum_left {M : Op d L} (l : List (Op d L))
    (h : ∀ T ∈ l, Commute T M) : Commute l.sum M := by
  induction l with
  | nil => exact Commute.zero_left M
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add_left (ih fun b hb => h b (by simp [hb]))

theorem commute_localElectrons_realize {S : SetOfSites d L} {T : Finset (Offset d)}
    (x : V d L) (p : PolynomialOn d T) (h : T.image (place (d := d) x) = S) :
    Commute (realize (d := d) x p) (localElectrons S) := by
  unfold realize
  dsimp only
  apply commute_list_sum_left
  intro A hA
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hA
  refine (commute_list_prod_left _ ?_).smul_left t.1
  intro B hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
  apply commute_localElectrons_bilinear
  · rw [← h]; exact Finset.mem_image_of_mem _ i.1.1.property
  · rw [← h]; exact Finset.mem_image_of_mem _ i.2.1.property

theorem commute_localElectrons_localTerm (S : SetOfSites d L) (P : Recipe d) :
    Commute (localTerm P S) (localElectrons S) := by
  unfold localTerm
  apply commute_list_sum_left
  intro A hA
  obtain ⟨sh, _, rfl⟩ := List.mem_map.mp hA
  refine Commute.sum_left _ _ _ fun x _ => ?_
  split
  · exact commute_localElectrons_realize x sh.words (by assumption)
  · exact Commute.zero_left _

theorem commute_localElectrons_adjoint {S : SetOfSites d L} {A : Op d L}
    (h : Commute A (localElectrons S)) :
    Commute (LinearMap.adjoint A) (localElectrons S) := by
  have hst := congrArg star h.eq
  rw [star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
    adjoint_eq_of_isSymmetric (localElectrons_isSymmetric S)] at hst
  exact hst.symm

/-- Diagonal pinch `⟨A⟩_S = ∑_{k=0}^{|S|} P_{S,k} A P_{S,k}` onto sectors of fixed local
doublon number in `S`. For `A` supported on `S` this equals `(2π)⁻¹ ∫₀^{2π} e^{itD} A e^{-itD} dt`. -/
def pinchDoublons (S : SetOfSites d L) (A : Op d L) : Op d L :=
  ∑ k ∈ Finset.range (S.card + 1),
    localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k

lemma localDoublonProj_apply (S : SetOfSites d L) (k : ℕ) (ψ : Vec d L) (X : Occupation d L) :
    localDoublonProj (d := d) S k ψ X =
      if (S ∩ doublons (d := d) X).card = k then ψ X else 0 := rfl

lemma localDoublonProj_isSymmetric (S : SetOfSites d L) (k : ℕ) :
    (localDoublonProj (d := d) S k).IsSymmetric :=
  countProj_isSymmetric _ k

lemma outsideCommute_localDoublonProj (S : SetOfSites d L) (k : ℕ) :
    OutsideCommute S (localDoublonProj (d := d) S k) := by
  refine outsideCommute_of_symm (localDoublonProj_isSymmetric S k) fun x hx σ => ?_
  apply LinearMap.ext
  intro ψ
  ext Y
  change localDoublonProj (d := d) S k (annihilate (x, σ) ψ) Y =
    annihilate (x, σ) (localDoublonProj (d := d) S k ψ) Y
  rw [localDoublonProj_apply, annihilate_apply, annihilate_apply]
  by_cases hY : (x, σ) ∈ Y
  · simp [hY]
  · rw [ite_eq_right hY, localDoublonProj_apply]
    have heq : S ∩ doublons (d := d) (insert (x, σ) Y) = S ∩ doublons (d := d) Y := by
      ext z
      by_cases hzS : z ∈ S
      · have hzx : z ≠ x := fun h => hx (h ▸ hzS)
        simp [doublons, hzS, hzx]
      · simp [hzS]
    rw [heq]
    split_ifs <;> simp

lemma commute_localElectrons_localDoublonProj (S : SetOfSites d L) (k : ℕ) :
    Commute (localDoublonProj (d := d) S k) (localElectrons S) := by
  apply LinearMap.ext
  intro ψ
  ext X
  change localDoublonProj (d := d) S k (localElectrons S ψ) X =
    localElectrons S (localDoublonProj (d := d) S k ψ) X
  rw [localDoublonProj_apply, localElectrons_apply, localElectrons_apply, localDoublonProj_apply]
  split_ifs <;> simp

lemma localDoublonProj_mul (S : SetOfSites d L) (k m : ℕ) :
    localDoublonProj (d := d) S k * localDoublonProj (d := d) S m =
      if k = m then localDoublonProj (d := d) S k else 0 := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [Module.End.mul_apply, localDoublonProj_apply, localDoublonProj_apply]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl, localDoublonProj_apply]
    split_ifs <;> simp
  · rw [ite_eq_right hkm]
    by_cases hm : (S ∩ doublons (d := d) X).card = m
    · simp [hm, Ne.symm hkm]
    · simp [hm]

lemma localDoublonProj_eq_zero_of_gt {S : SetOfSites d L} {m : ℕ} (hm : S.card < m) :
    localDoublonProj (d := d) S m = 0 := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [localDoublonProj_apply]
  have hle : (S ∩ doublons (d := d) X).card ≤ S.card :=
    Finset.card_le_card Finset.inter_subset_left
  have hne : (S ∩ doublons (d := d) X).card ≠ m := by omega
  simp [hne]

theorem pinchDoublons_isSymmetric (S : SetOfSites d L) {A : Op d L} (hA : A.IsSymmetric) :
    (pinchDoublons S A).IsSymmetric := by
  refine LinearMap.isSymmetric_sum _ fun k _ φ ψ => ?_
  have hP := localDoublonProj_isSymmetric (d := d) S k
  change ⟪localDoublonProj S k (A (localDoublonProj S k φ)), ψ⟫_ℂ =
    ⟪φ, localDoublonProj S k (A (localDoublonProj S k ψ))⟫_ℂ
  rw [hP _ ψ, hA _ _, hP φ _]

theorem outsideCommute_pinchDoublons {S : SetOfSites d L} {A : Op d L}
    (hA : OutsideCommute S A) :
    OutsideCommute S (pinchDoublons S A) := by
  unfold pinchDoublons
  generalize Finset.range (S.card + 1) = R
  induction R using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OutsideCommute.zero S
  | @insert k R hnot ih =>
    rw [Finset.sum_insert hnot]
    exact (((outsideCommute_localDoublonProj S k).mul hA).mul
      (outsideCommute_localDoublonProj S k)).add ih

theorem commute_localElectrons_pinchDoublons {S : SetOfSites d L} {A : Op d L}
    (hA : Commute A (localElectrons S)) :
    Commute (pinchDoublons S A) (localElectrons S) := by
  unfold pinchDoublons
  refine Commute.sum_left _ _ _ fun k _ => ?_
  exact ((commute_localElectrons_localDoublonProj S k).mul_left hA).mul_left
    (commute_localElectrons_localDoublonProj S k)

theorem commute_localDoublons_pinchDoublons (S : SetOfSites d L) (A : Op d L) :
    Commute (pinchDoublons S A) (localDoublons S) := by
  rw [commute_localDoublons_iff]
  intro m
  by_cases hm : m < S.card + 1
  · have hmem : m ∈ Finset.range (S.card + 1) := Finset.mem_range.mpr hm
    show pinchDoublons S A * localDoublonProj S m = localDoublonProj S m * pinchDoublons S A
    unfold pinchDoublons
    have hL : (∑ k ∈ Finset.range (S.card + 1),
        localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k) *
          localDoublonProj (d := d) S m =
        localDoublonProj (d := d) S m * A * localDoublonProj (d := d) S m := by
      rw [Finset.sum_mul, Finset.sum_eq_single m]
      · rw [mul_assoc, localDoublonProj_mul, ite_eq_left rfl]
      · intro k _ hkm
        rw [mul_assoc, localDoublonProj_mul, ite_eq_right hkm, mul_zero]
      · exact fun h => absurd hmem h
    have hR : localDoublonProj (d := d) S m * (∑ k ∈ Finset.range (S.card + 1),
        localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k) =
        localDoublonProj (d := d) S m * A * localDoublonProj (d := d) S m := by
      rw [Finset.mul_sum, Finset.sum_eq_single m]
      · rw [← mul_assoc, ← mul_assoc, localDoublonProj_mul, ite_eq_left rfl]
      · intro k _ hkm
        rw [← mul_assoc, ← mul_assoc, localDoublonProj_mul, ite_eq_right (Ne.symm hkm),
          zero_mul, zero_mul]
      · exact fun h => absurd hmem h
    rw [hL, hR]
  · have hgt : S.card < m := by omega
    rw [localDoublonProj_eq_zero_of_gt hgt]
    exact Commute.zero_right _

theorem onorm_pinchDoublons_le (S : SetOfSites d L) (A : Op d L) :
    onorm (d := d) (pinchDoublons S A) ≤ onorm (d := d) A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (onorm_nonneg A) fun ψ => ?_
  apply le_of_sq_le_sq _ (mul_nonneg (onorm_nonneg A) (norm_nonneg ψ))
  have north : ‖pinchDoublons S A ψ‖ ^ 2 =
      ∑ k ∈ Finset.range (S.card + 1),
        ‖(localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k) ψ‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    set k₀ := (S ∩ doublons (d := d) X).card
    have hk₀ : k₀ ∈ Finset.range (S.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
    have hL : pinchDoublons S A ψ X =
        (localDoublonProj (d := d) S k₀ * A * localDoublonProj (d := d) S k₀) ψ X := by
      rw [pinchDoublons, end_sum_apply]
      refine Finset.sum_eq_single k₀ ?_ (fun h => absurd hk₀ h)
      intro k _ hk
      change localDoublonProj S k (A (localDoublonProj S k ψ)) X = 0
      rw [localDoublonProj_apply, ite_eq_right hk.symm]
    rw [hL]
    symm
    refine Finset.sum_eq_single k₀ ?_ (fun h => absurd hk₀ h)
    intro k _ hk
    have h0 : (localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k) ψ X = 0 := by
      change localDoublonProj S k (A (localDoublonProj S k ψ)) X = 0
      rw [localDoublonProj_apply, ite_eq_right hk.symm]
    rw [h0, norm_zero, zero_pow two_ne_zero]
  have hpart : (∑ k ∈ Finset.range (S.card + 1), ‖localDoublonProj (d := d) S k ψ‖ ^ 2) =
      ‖ψ‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    set k₀ := (S ∩ doublons (d := d) X).card
    have hk₀ : k₀ ∈ Finset.range (S.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
    rw [Finset.sum_eq_single k₀]
    · rw [localDoublonProj_apply, ite_eq_left rfl]
    · intro k _ hk
      rw [localDoublonProj_apply, ite_eq_right hk.symm, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd hk₀ h
  change ‖pinchDoublons S A ψ‖ ^ 2 ≤ (onorm (d := d) A * ‖ψ‖) ^ 2
  rw [north, mul_pow, ← hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hPk_le : ∀ φ : Vec d L, ‖localDoublonProj (d := d) S k φ‖ ≤ ‖φ‖ := by
    intro φ
    apply le_of_sq_le_sq _ (norm_nonneg φ)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [localDoublonProj, countProj_apply]
    split_ifs <;> [exact le_rfl; simp]
  have h1 : ‖(localDoublonProj (d := d) S k * A * localDoublonProj (d := d) S k) ψ‖ ≤
      onorm (d := d) A * ‖localDoublonProj (d := d) S k ψ‖ := by
    change ‖localDoublonProj S k (A (localDoublonProj S k ψ))‖ ≤ _
    exact (hPk_le _).trans ((LinearMap.toContinuousLinearMap A).le_opNorm _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa only [mul_pow] using h2

/-- On the projected subspace `D = 0`, pinching local doublons agrees with global compression `Π A Π`. -/
theorem pinchDoublons_on_projected {S : SetOfSites d L} {A : Op d L}
    (hout : OutsideCommute S A) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    pinchDoublons S A ψ = compress (d := d) A ψ := by
  have hc0 : Charge (d := d) 0 ψ := by
    intro X hX
    apply hp X
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hX)
    have hxd : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X := by simpa [doublons] using hx
    exact fun hnd => hnd x hxd
  have hD : Commute (D d L) (pinchDoublons S A) :=
    commute_D_of_local (outsideCommute_pinchDoublons hout) (commute_localDoublons_pinchDoublons S A)
  have hpres : pinchDoublons S A ψ ∈ projectedSpace (V d L) :=
    charge_zero_projected (charge_preserved hD hc0)
  have hP0_right : ∀ φ ∈ projectedSpace (V d L), localDoublonProj (d := d) S 0 φ = φ := by
    intro φ hφ
    ext X
    rw [localDoublonProj, countProj_apply]
    by_cases hnd : NoDouble X
    · have hem : doublons (d := d) X = ∅ := by ext x; simp [doublons, hnd x]
      simp [hem]
    · simp [hφ X hnd]
  have hPk_right : ∀ k ≠ 0, ∀ φ ∈ projectedSpace (V d L), localDoublonProj (d := d) S k φ = 0 := by
    intro k hk φ hφ
    ext X
    rw [localDoublonProj, countProj_apply]
    by_cases hnd : NoDouble X
    · have hem : doublons (d := d) X = ∅ := by ext x; simp [doublons, hnd x]
      simp [hem, Ne.symm hk]
    · simp [hφ X hnd]
  calc
    pinchDoublons S A ψ
      = projectionOp (V d L) (pinchDoublons S A ψ) := (projectionOp_eq_self hpres).symm
    _ = projectionOp (V d L) (localDoublonProj (d := d) S 0 (A ψ)) := by
        congr 1
        unfold pinchDoublons
        rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
        · simp only [Module.End.mul_apply]
          rw [hP0_right ψ hp]
        · intro k _ hk
          simp only [Module.End.mul_apply]
          rw [hPk_right k hk ψ hp, map_zero, map_zero]
        · simp
    _ = compress (d := d) A ψ := by
        ext X
        rw [compress, Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hp]
        change (if NoDouble X then localDoublonProj S 0 (A ψ) X else 0) =
          if NoDouble X then A ψ X else 0
        by_cases hnd : NoDouble X
        · have hem : doublons (d := d) X = ∅ := by ext x; simp [doublons, hnd x]
          simp [hnd, localDoublonProj, countProj_apply, hem]
        · simp [hnd]

/-- Symmetric, doublon-conserving Fock-space term constructed from any CAR `Recipe d`. -/
def dressedRecipeTerm (P : Recipe d) (S : SetOfSites d L) : Op d L :=
  pinchDoublons S (((1 / 2 : ℝ) : ℂ) • (localTerm P S + LinearMap.adjoint (localTerm P S)))

theorem dressedRecipeTerm_isSymmetric (P : Recipe d) (S : SetOfSites d L) :
    (dressedRecipeTerm P S).IsSymmetric := by
  apply pinchDoublons_isSymmetric
  refine LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) fun φ ψ => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, add_comm]

theorem outsideCommute_dressedRecipeTerm (P : Recipe d) (S : SetOfSites d L) :
    OutsideCommute S (dressedRecipeTerm P S) :=
  outsideCommute_pinchDoublons
    (((OutsideCommute.of_recipe S P).add (OutsideCommute.of_recipe S P).adjoint).smul _)

theorem commute_localElectrons_dressedRecipeTerm (P : Recipe d) (S : SetOfSites d L) :
    Commute (dressedRecipeTerm P S) (localElectrons S) :=
  commute_localElectrons_pinchDoublons
    (((commute_localElectrons_localTerm S P).add_left
      (commute_localElectrons_adjoint (commute_localElectrons_localTerm S P))).smul_left _)

theorem commute_localDoublons_dressedRecipeTerm (P : Recipe d) (S : SetOfSites d L) :
    Commute (dressedRecipeTerm P S) (localDoublons S) :=
  commute_localDoublons_pinchDoublons S _

/-- Nearest-neighbor `D`-conserving hopping term `V_{0,{x,y}}` on an unordered bond `{x, y}`. -/
def bondHopD (x y : V d L) : Op d L :=
  pinchDoublons {x, y}
    (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)))

theorem bondHopD_isSymmetric (x y : V d L) : (bondHopD x y).IsSymmetric := by
  apply pinchDoublons_isSymmetric
  have hsum : (∑ σ : Fin 2,
      (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)) : Op d L).IsSymmetric := by
    refine LinearMap.isSymmetric_sum _ fun σ _ φ ψ => ?_
    have hadj1 : LinearMap.adjoint (create (x, σ) * annihilate (y, σ) : Op d L) =
        create (y, σ) * annihilate (x, σ) := by
      change star (create (x, σ) * annihilate (y, σ)) = _
      rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, create,
        LinearMap.adjoint_adjoint]
      rfl
    have hadj2 : LinearMap.adjoint (create (y, σ) * annihilate (x, σ) : Op d L) =
        create (x, σ) * annihilate (y, σ) := by
      change star (create (y, σ) * annihilate (x, σ)) = _
      rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, create,
        LinearMap.adjoint_adjoint]
      rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
      ← LinearMap.adjoint_inner_right, hadj1, ← LinearMap.adjoint_inner_right, hadj2, add_comm]
  intro φ ψ
  rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hsum φ ψ]

theorem outsideCommute_bondHopD (x y : V d L) : OutsideCommute {x, y} (bondHopD x y) := by
  apply outsideCommute_pinchDoublons
  apply OutsideCommute.neg
  have hx : x ∈ ({x, y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x, y} : SetOfSites d L) := by simp
  rw [Fin.sum_univ_two]
  exact ((OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx)).add
    ((OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx))

theorem commute_localElectrons_bondHopD (x y : V d L) :
    Commute (bondHopD x y) (localElectrons {x, y}) := by
  apply commute_localElectrons_pinchDoublons
  have hx : x ∈ ({x, y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x, y} : SetOfSites d L) := by simp
  refine (Commute.sum_left _ _ _ fun σ _ => ?_).neg_left
  exact (commute_localElectrons_bilinear hx hy).add_left
    (commute_localElectrons_bilinear hy hx)

theorem commute_localDoublons_bondHopD (x y : V d L) :
    Commute (bondHopD x y) (localDoublons {x, y}) :=
  commute_localDoublons_pinchDoublons {x, y} _

lemma outsideCommute_sum {α : Type*} (s : Finset α) (f : α → Op d L)
    (S : SetOfSites d L) (hf : ∀ a ∈ s, OutsideCommute S (f a)) :
    OutsideCommute S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OutsideCommute.zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem onorm_mul_le (A B : Op d L) :
    onorm (d := d) (A * B) ≤ onorm (d := d) A * onorm (d := d) B := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (onorm_nonneg A) (onorm_nonneg B)) fun ψ => ?_
  have h1 : ‖(LinearMap.toContinuousLinearMap (A * B)) ψ‖ =
      ‖(LinearMap.toContinuousLinearMap A) ((LinearMap.toContinuousLinearMap B) ψ)‖ := rfl
  rw [h1, mul_assoc]
  exact ((LinearMap.toContinuousLinearMap A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap B).le_opNorm ψ) (onorm_nonneg A))

theorem onorm_annihilate_le (a : V d L × Fin 2) :
    onorm (d := d) (annihilate a) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  have hclm : ‖(LinearMap.toContinuousLinearMap (annihilate a)) ψ‖ = ‖annihilate a ψ‖ := rfl
  rw [hclm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ X : Occupation d L,
      ‖annihilate a ψ X‖ ^ 2 = if a ∈ X then 0 else ‖ψ (insert a X)‖ ^ 2 := by
    intro X
    rw [annihilate_apply]
    by_cases ha : a ∈ X
    · simp [ha]
    · have h1 : ‖(jwSign a X : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, jwSign_mul_self]
      rw [ite_eq_right ha, ite_eq_right ha, norm_mul, mul_pow, h1, one_mul]
  simp_rw [hterm]
  let F := (Finset.univ : Finset (Occupation d L)).filter (fun X => a ∉ X)
  have hfilt : (∑ X : Occupation d L, if a ∈ X then (0 : ℝ) else ‖ψ (insert a X)‖ ^ 2) =
      ∑ X ∈ F, ‖ψ (insert a X)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases ha : a ∈ X <;> simp [ha]
  rw [hfilt]
  have hinj : Set.InjOn (insert a) (F : Set (Occupation d L)) := by
    intro X₁ h₁ X₂ h₂ heq
    have hna₁ : a ∉ X₁ := (Finset.mem_filter.mp h₁).2
    have hna₂ : a ∉ X₂ := (Finset.mem_filter.mp h₂).2
    have her := congrArg (fun Y : Occupation d L => Y.erase a) heq
    simpa [Finset.erase_insert hna₁, Finset.erase_insert hna₂] using her
  have himg : (∑ Y ∈ F.image (insert a), ‖ψ Y‖ ^ 2) = ∑ X ∈ F, ‖ψ (insert a X)‖ ^ 2 :=
    Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem onorm_create_le (a : V d L × Fin 2) :
    onorm (d := d) (create a) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  have hclm : ‖(LinearMap.toContinuousLinearMap (create a)) ψ‖ = ‖create a ψ‖ := rfl
  rw [hclm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ X : Occupation d L,
      ‖create a ψ X‖ ^ 2 = if a ∈ X then ‖ψ (X.erase a)‖ ^ 2 else 0 := by
    intro X
    rw [create_apply]
    by_cases ha : a ∈ X
    · have h1 : ‖(jwSign a (X.erase a) : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, jwSign_mul_self]
      rw [ite_eq_left ha, ite_eq_left ha, norm_mul, mul_pow, h1, one_mul]
    · simp [ha]
  simp_rw [hterm]
  let F := (Finset.univ : Finset (Occupation d L)).filter (fun X => a ∈ X)
  have hfilt : (∑ X : Occupation d L, if a ∈ X then ‖ψ (X.erase a)‖ ^ 2 else (0 : ℝ)) =
      ∑ X ∈ F, ‖ψ (X.erase a)‖ ^ 2 := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hinj : Set.InjOn (fun X : Occupation d L => X.erase a) (F : Set (Occupation d L)) := by
    intro X₁ h₁ X₂ h₂ heq
    have ha₁ : a ∈ X₁ := (Finset.mem_filter.mp h₁).2
    have ha₂ : a ∈ X₂ := (Finset.mem_filter.mp h₂).2
    have hins := congrArg (insert a) heq
    simpa [Finset.insert_erase ha₁, Finset.insert_erase ha₂] using hins
  have himg : (∑ Y ∈ F.image (fun X : Occupation d L => X.erase a), ‖ψ Y‖ ^ 2) =
      ∑ X ∈ F, ‖ψ (X.erase a)‖ ^ 2 :=
    Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem onorm_bondHopD_le (x y : V d L) : onorm (d := d) (bondHopD x y) ≤ 4 := by
  refine (onorm_pinchDoublons_le {x, y} _).trans ?_
  have hneg : onorm (d := d)
      (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))) =
      onorm (d := d)
        (∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))) := by
    unfold onorm; rw [map_neg, norm_neg]
  rw [hneg]
  have hsum : onorm (d := d)
      (∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))) ≤
      ∑ σ : Fin 2, onorm (d := d)
        (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)) := by
    unfold onorm; rw [map_sum]; exact norm_sum_le _ _
  refine hsum.trans ?_
  have hσ : ∀ σ : Fin 2, onorm (d := d)
      (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)) ≤ 2 := by
    intro σ
    have hadd : onorm (d := d)
        (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)) ≤
        onorm (d := d) (create (x, σ) * annihilate (y, σ)) +
        onorm (d := d) (create (y, σ) * annihilate (x, σ)) := by
      unfold onorm; rw [map_add]; exact norm_add_le _ _
    have h1 : onorm (d := d) (create (x, σ) * annihilate (y, σ)) ≤ 1 := by
      refine (onorm_mul_le _ _).trans ?_
      nlinarith [onorm_create_le (x, σ), onorm_annihilate_le (y, σ),
        onorm_nonneg (create (x, σ)), onorm_nonneg (annihilate (y, σ))]
    have h2 : onorm (d := d) (create (y, σ) * annihilate (x, σ)) ≤ 1 := by
      refine (onorm_mul_le _ _).trans ?_
      nlinarith [onorm_create_le (y, σ), onorm_annihilate_le (x, σ),
        onorm_nonneg (create (y, σ)), onorm_nonneg (annihilate (x, σ))]
    linarith
  rw [Fin.sum_univ_two]
  linarith [hσ 0, hσ 1]

end FixedU
