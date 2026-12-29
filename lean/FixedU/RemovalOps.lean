-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Effective
public import FixedU.Contour
public import FixedU.Count
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Vectors supported on occupation configurations with exactly `m` empty sites. -/
def Vacancy (m : ℕ) (ψ : Vec d L) : Prop :=
  ∀ X : Occupation d L, (vacant (d := d) X).card ≠ m → ψ X = 0

/-- Total empty-site number operator `∑_y p_y` on the torus. -/
def E (d : Dim) (L : ℕ) [NeZero L] : Op d L := ∑ y : V d L, emptyOp y

lemma empty_apply (y : V d L) (ψ : Vec d L) (X : Occupation d L) :
    emptyOp y ψ X = if (y, (0 : Fin 2)) ∉ X ∧ (y, (1 : Fin 2)) ∉ X then ψ X else 0 := by
  unfold emptyOp
  rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, PiLp.sub_apply,
    create_annihilate_self_apply, LinearMap.sub_apply, Module.End.one_apply, PiLp.sub_apply,
    create_annihilate_self_apply]
  by_cases h0 : (y, (0 : Fin 2)) ∈ X <;> by_cases h1 : (y, (1 : Fin 2)) ∈ X <;> simp [h0, h1]

lemma E_apply (ψ : Vec d L) (X : Occupation d L) :
    E d L ψ X = ((vacant (d := d) X).card : ℂ) * ψ X := by
  rw [E, end_sum_apply]
  simp_rw [empty_apply (d := d)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma vacancy_eigen {m : ℕ} {ψ : Vec d L} (hv : Vacancy (d := d) m ψ) :
    E d L ψ = (m : ℂ) • ψ := by
  ext X
  rw [E_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : (vacant (d := d) X).card = m
  · rw [h]
  · rw [hv X h]; simp

lemma e_vacancy {m : ℕ} {ψ : Vec d L} (hv : Vacancy (d := d) m ψ) :
    expect (E d L) ψ = m * ‖ψ‖ ^ 2 := by
  rw [expect, vacancy_eigen hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma doubleOp_isSymmetric (x : V d L) : (doubleOp x : Op d L).IsSymmetric := by
  intro ψ χ
  simp only [PiLp.inner_apply, double_apply (d := d)]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs <;> simp

lemma D_isSymmetric : (D d L).IsSymmetric :=
  LinearMap.isSymmetric_sum Finset.univ fun x _ => doubleOp_isSymmetric x

lemma emptyOp_isSymmetric (y : V d L) : (emptyOp y : Op d L).IsSymmetric := by
  intro ψ χ
  simp only [PiLp.inner_apply, empty_apply (d := d)]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs <;> simp

lemma E_isSymmetric : (E d L).IsSymmetric :=
  LinearMap.isSymmetric_sum Finset.univ fun y _ => emptyOp_isSymmetric y

lemma adjoint_eq_of_isSymmetric {A : Op d L} (hA : A.IsSymmetric) :
    LinearMap.adjoint A = A :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hA

lemma doubleOp_expect_eq (x : V d L) (ψ : Vec d L) :
    expect (doubleOp x) ψ =
      ∑ X : Occupation d L, if x ∈ doublons (d := d) X then ‖ψ X‖ ^ 2 else 0 := by
  rw [expect, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [double_apply (d := d)]
  by_cases hx : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X
  · have hm : x ∈ doublons (d := d) X := by simpa [doublons] using hx
    simp [hx, hm, ← Complex.ofReal_pow]
  · have hm : x ∉ doublons (d := d) X := by simpa [doublons] using hx
    simp [hx, hm]

lemma emptyOp_expect_eq (y : V d L) (ψ : Vec d L) :
    expect (emptyOp y) ψ =
      ∑ X : Occupation d L, if y ∈ vacant (d := d) X then ‖ψ X‖ ^ 2 else 0 := by
  rw [expect, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [empty_apply (d := d)]
  by_cases hy : (y, (0 : Fin 2)) ∉ X ∧ (y, (1 : Fin 2)) ∉ X
  · have hm : y ∈ vacant (d := d) X := by simpa [vacant] using hy
    simp [hy, hm, ← Complex.ofReal_pow]
  · have hm : y ∉ vacant (d := d) X := by simpa [vacant] using hy
    simp [hy, hm]

lemma doubleOp_expect_nonneg (x : V d L) (ψ : Vec d L) : 0 ≤ expect (doubleOp x) ψ := by
  rw [doubleOp_expect_eq]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma emptyOp_expect_nonneg (y : V d L) (ψ : Vec d L) : 0 ≤ expect (emptyOp y) ψ := by
  rw [emptyOp_expect_eq]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma norm_doubleOp_le (x : V d L) (ψ : Vec d L) : ‖doubleOp x ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [double_apply (d := d)]
  split_ifs <;> [exact le_rfl; simp]

lemma norm_emptyOp_le (y : V d L) (ψ : Vec d L) : ‖emptyOp y ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [empty_apply (d := d)]
  split_ifs <;> [exact le_rfl; simp]

/-- Exact site-charge balance `|X| + |vacant X| = N + |doublons X|` on every configuration. -/
theorem card_add_vacant_eq (X : Occupation d L) :
    X.card + (vacant (d := d) X).card = torusSites d L + (doublons (d := d) X).card := by
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V, Site, torusSites]
  have h := missing_formula (d := d) Finset.univ X
  simp only [missing, Finset.card_univ, hn, Finset.mem_univ, Finset.filter_true,
    Finset.univ_inter] at h
  change (torusSites d L : ℝ) - (X.card : ℝ) =
    ((vacant (d := d) X).card : ℝ) - ((doublons (d := d) X).card : ℝ) at h
  have hr : ((X.card + (vacant (d := d) X).card : ℕ) : ℝ) =
      ((torusSites d L + (doublons (d := d) X).card : ℕ) : ℝ) := by
    push_cast
    linarith only [h]
  exact_mod_cast hr

theorem two_mul_doublons_le_card (X : Occupation d L) :
    2 * (doublons (d := d) X).card ≤ X.card := by
  have hsub : doublons (d := d) X ×ˢ (Finset.univ : Finset (Fin 2)) ⊆ X := by
    intro p hp
    have hx : (p.1, (0 : Fin 2)) ∈ X ∧ (p.1, (1 : Fin 2)) ∈ X := by
      simpa [doublons] using (Finset.mem_product.mp hp).1
    rcases p with ⟨x, σ⟩
    fin_cases σ
    · exact hx.1
    · exact hx.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem vacancy_of_sector_charge {h j : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (hc : Charge (d := d) j ψ) :
    Vacancy (d := d) (h + j) ψ := by
  intro X hX
  by_cases he : X.card = torusSites d L - h
  · by_cases hd : (doublons (d := d) X).card = j
    · exfalso
      have hb := card_add_vacant_eq (d := d) X
      omega
    · exact hc X hd
  · exact hp X he

/-- Remove a spin-down electron at a doubly occupied site `x`: `v_x = c_{x↓} D_x`. -/
def removeDown (x : V d L) : Op d L :=
  annihilate (x, (1 : Fin 2)) * doubleOp x

/-- Fill an empty site `y` with a spin-up electron: `w_y = c†_{y↑} P_{empty,y}`. -/
def fillUp (y : V d L) : Op d L :=
  create (y, (0 : Fin 2)) * emptyOp y

lemma removeDown_apply (x : V d L) (ψ : Vec d L) (Y : Occupation d L) :
    removeDown x ψ Y =
      if (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y then
        (jwSign (x, (1 : Fin 2)) Y : ℂ) * ψ (insert (x, (1 : Fin 2)) Y)
      else 0 := by
  unfold removeDown
  rw [Module.End.mul_apply, annihilate_apply, double_apply (d := d)]
  by_cases h1 : (x, (1 : Fin 2)) ∈ Y
  · simp [h1]
  · by_cases h0 : (x, (0 : Fin 2)) ∈ Y <;> simp [h0, h1]

lemma fillUp_apply (y : V d L) (ψ : Vec d L) (Z : Occupation d L) :
    fillUp y ψ Z =
      if (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z then
        (jwSign (y, (0 : Fin 2)) (Z.erase (y, (0 : Fin 2))) : ℂ) *
          ψ (Z.erase (y, (0 : Fin 2)))
      else 0 := by
  unfold fillUp
  rw [Module.End.mul_apply, create_apply, empty_apply (d := d)]
  by_cases h0 : (y, (0 : Fin 2)) ∈ Z
  · by_cases h1 : (y, (1 : Fin 2)) ∈ Z <;> simp [h0, h1]
  · simp [h0]

lemma adjoint_removeDown (x : V d L) :
    LinearMap.adjoint (removeDown (d := d) x) = doubleOp x * create (x, (1 : Fin 2)) := by
  change star (annihilate (x, (1 : Fin 2)) * doubleOp x) = _
  rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
    adjoint_eq_of_isSymmetric (doubleOp_isSymmetric x)]
  rfl

lemma adjoint_fillUp (y : V d L) :
    LinearMap.adjoint (fillUp (d := d) y) = emptyOp y * annihilate (y, (0 : Fin 2)) := by
  change star (create (y, (0 : Fin 2)) * emptyOp y) = _
  rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
    adjoint_eq_of_isSymmetric (emptyOp_isSymmetric y), create, LinearMap.adjoint_adjoint]

theorem adjoint_removeDown_mul_self (x : V d L) :
    LinearMap.adjoint (removeDown (d := d) x) * removeDown x = doubleOp x := by
  ext ψ Z
  rw [adjoint_removeDown, mul_assoc, Module.End.mul_apply, double_apply (d := d),
    double_apply (d := d)]
  by_cases hx : (x, (0 : Fin 2)) ∈ Z ∧ (x, (1 : Fin 2)) ∈ Z
  · rw [ite_eq_left hx, ite_eq_left hx, Module.End.mul_apply, create_apply,
      ite_eq_left hx.2, removeDown_apply]
    have h0 : (x, (0 : Fin 2)) ∈ Z.erase (x, (1 : Fin 2)) :=
      Finset.mem_erase.mpr ⟨by simp, hx.1⟩
    have h1 : (x, (1 : Fin 2)) ∉ Z.erase (x, (1 : Fin 2)) := Finset.notMem_erase _ _
    rw [ite_eq_left ⟨h0, h1⟩, Finset.insert_erase hx.2, ← mul_assoc, ← Complex.ofReal_mul,
      jwSign_mul_self, Complex.ofReal_one, one_mul]
  · simp [hx]

theorem adjoint_fillUp_mul_self (y : V d L) :
    LinearMap.adjoint (fillUp (d := d) y) * fillUp y = emptyOp y := by
  ext ψ Y
  rw [adjoint_fillUp, mul_assoc, Module.End.mul_apply, empty_apply (d := d),
    empty_apply (d := d)]
  by_cases hy : (y, (0 : Fin 2)) ∉ Y ∧ (y, (1 : Fin 2)) ∉ Y
  · rw [ite_eq_left hy, ite_eq_left hy, Module.End.mul_apply, annihilate_apply,
      ite_eq_right hy.1, fillUp_apply]
    have h0 : (y, (0 : Fin 2)) ∈ insert (y, (0 : Fin 2)) Y := Finset.mem_insert_self _ _
    have h1 : (y, (1 : Fin 2)) ∉ insert (y, (0 : Fin 2)) Y := by simp [hy.2]
    rw [ite_eq_left ⟨h0, h1⟩, Finset.erase_insert hy.1, ← mul_assoc, ← Complex.ofReal_mul,
      jwSign_mul_self, Complex.ofReal_one, one_mul]
  · simp [hy]

lemma norm_sq_removeDown (x : V d L) (ψ : Vec d L) :
    ‖removeDown x ψ‖ ^ 2 = expect (doubleOp x) ψ := by
  have h : ⟪removeDown x ψ, removeDown x ψ⟫_ℂ = ⟪ψ, doubleOp x ψ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Module.End.mul_apply, adjoint_removeDown_mul_self]
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  simpa [expect, ← Complex.ofReal_pow] using hre

lemma norm_sq_fillUp (y : V d L) (ψ : Vec d L) :
    ‖fillUp y ψ‖ ^ 2 = expect (emptyOp y) ψ := by
  have h : ⟪fillUp y ψ, fillUp y ψ⟫_ℂ = ⟪ψ, emptyOp y ψ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Module.End.mul_apply, adjoint_fillUp_mul_self]
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  simpa [expect, ← Complex.ofReal_pow] using hre

lemma norm_removeDown_le (x : V d L) (ψ : Vec d L) : ‖removeDown x ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  rw [norm_sq_removeDown, doubleOp_expect_eq, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs <;> [exact le_rfl; positivity]

lemma norm_fillUp_le (y : V d L) (ψ : Vec d L) : ‖fillUp y ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg ψ)
  rw [norm_sq_fillUp, emptyOp_expect_eq, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs <;> [exact le_rfl; positivity]

lemma sum_norm_sq_removeDown (ψ : Vec d L) :
    (∑ x : V d L, ‖removeDown x ψ‖ ^ 2) = expect (D d L) ψ := by
  simp_rw [norm_sq_removeDown]
  simp [D, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]

lemma sum_norm_sq_fillUp (ψ : Vec d L) :
    (∑ y : V d L, ‖fillUp y ψ‖ ^ 2) = expect (E d L) ψ := by
  simp_rw [norm_sq_fillUp]
  simp [E, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]

lemma doublons_insert_down {x : V d L} {Y : Occupation d L}
    (h0 : (x, (0 : Fin 2)) ∈ Y) (h1 : (x, (1 : Fin 2)) ∉ Y) :
    doublons (d := d) (insert (x, (1 : Fin 2)) Y) = insert x (doublons (d := d) Y) := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    simp [doublons, h0]
  · simp [doublons, hzx]

lemma vacant_insert_down {x : V d L} {Y : Occupation d L}
    (h0 : (x, (0 : Fin 2)) ∈ Y) :
    vacant (d := d) (insert (x, (1 : Fin 2)) Y) = vacant (d := d) Y := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    simp [vacant, h0]
  · simp [vacant, hzx]

lemma doublons_erase_up {y : V d L} {Z : Occupation d L}
    (h1 : (y, (1 : Fin 2)) ∉ Z) :
    doublons (d := d) (Z.erase (y, (0 : Fin 2))) = doublons (d := d) Z := by
  ext z
  by_cases hzy : z = y
  · subst hzy
    simp [doublons, h1]
  · simp [doublons, hzy]

lemma vacant_erase_up {y : V d L} {Z : Occupation d L}
    (h0 : (y, (0 : Fin 2)) ∈ Z) (h1 : (y, (1 : Fin 2)) ∉ Z) :
    vacant (d := d) (Z.erase (y, (0 : Fin 2))) = insert y (vacant (d := d) Z) := by
  ext z
  by_cases hzy : z = y
  · subst hzy
    simp [vacant, h0, h1]
  · simp [vacant, hzy]

theorem removeDown_electronSector {n : ℕ} {ψ : Vec d L}
    (hp : ψ ∈ electronSector (V d L × Fin 2) (n + 1)) (x : V d L) :
    removeDown x ψ ∈ electronSector (V d L × Fin 2) n := by
  intro Y hY
  rw [removeDown_apply]
  by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
  · rw [ite_eq_left hx, hp (insert (x, (1 : Fin 2)) Y), mul_zero]
    rw [Finset.card_insert_of_notMem hx.2]
    omega
  · simp [hx]

theorem fillUp_electronSector {n : ℕ} {ψ : Vec d L}
    (hp : ψ ∈ electronSector (V d L × Fin 2) n) (y : V d L) :
    fillUp y ψ ∈ electronSector (V d L × Fin 2) (n + 1) := by
  intro Z hZ
  rw [fillUp_apply]
  by_cases hy : (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z
  · rw [ite_eq_left hy, hp (Z.erase (y, (0 : Fin 2))), mul_zero]
    have hc := Finset.card_erase_add_one hy.1
    omega
  · simp [hy]

theorem removeDown_sectorH {h : ℕ} (hh : h + 1 ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (x : V d L) :
    removeDown x ψ ∈ sectorH d L (h + 1) := by
  unfold sectorH at hp ⊢
  have heq : torusSites d L - h = (torusSites d L - (h + 1)) + 1 := by omega
  rw [heq] at hp
  exact removeDown_electronSector hp x

theorem fillUp_sectorH {h : ℕ} (hh : h + 1 ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L (h + 1)) (y : V d L) :
    fillUp y ψ ∈ sectorH d L h := by
  unfold sectorH at hp ⊢
  have heq : torusSites d L - h = (torusSites d L - (h + 1)) + 1 := by omega
  rw [heq]
  exact fillUp_electronSector hp y

theorem fillUp_removeDown_sectorH {h : ℕ} {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (x y : V d L) :
    fillUp y (removeDown x ψ) ∈ sectorH d L h := by
  intro Z hZ
  rw [fillUp_apply]
  by_cases hy : (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z
  · rw [ite_eq_left hy, removeDown_apply]
    set Y := Z.erase (y, (0 : Fin 2))
    by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
    · rw [ite_eq_left hx, hp (insert (x, (1 : Fin 2)) Y), mul_zero, mul_zero]
      have hc1 : Y.card + 1 = Z.card := Finset.card_erase_add_one hy.1
      have hc2 : (insert (x, (1 : Fin 2)) Y).card = Y.card + 1 :=
        Finset.card_insert_of_notMem hx.2
      omega
    · rw [ite_eq_right hx, mul_zero]
  · simp [hy]

theorem removeDown_charge {j : ℕ} {ψ : Vec d L}
    (hc : Charge (d := d) (j + 1) ψ) (x : V d L) :
    Charge (d := d) j (removeDown x ψ) := by
  intro Y hY
  rw [removeDown_apply]
  by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
  · rw [ite_eq_left hx, hc (insert (x, (1 : Fin 2)) Y), mul_zero]
    have hnot : x ∉ doublons (d := d) Y := by simp [doublons, hx.2]
    rw [doublons_insert_down hx.1 hx.2, Finset.card_insert_of_notMem hnot]
    omega
  · simp [hx]

theorem removeDown_vacancy {m : ℕ} {ψ : Vec d L}
    (hv : Vacancy (d := d) m ψ) (x : V d L) :
    Vacancy (d := d) m (removeDown x ψ) := by
  intro Y hY
  rw [removeDown_apply]
  by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
  · rw [ite_eq_left hx, hv (insert (x, (1 : Fin 2)) Y), mul_zero]
    rwa [vacant_insert_down hx.1]
  · simp [hx]

theorem fillUp_charge {j : ℕ} {ψ : Vec d L}
    (hc : Charge (d := d) j ψ) (y : V d L) :
    Charge (d := d) j (fillUp y ψ) := by
  intro Z hZ
  rw [fillUp_apply]
  by_cases hy : (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z
  · rw [ite_eq_left hy, hc (Z.erase (y, (0 : Fin 2))), mul_zero]
    rwa [doublons_erase_up hy.2]
  · simp [hy]

theorem fillUp_vacancy {m : ℕ} {ψ : Vec d L}
    (hv : Vacancy (d := d) (m + 1) ψ) (y : V d L) :
    Vacancy (d := d) m (fillUp y ψ) := by
  intro Z hZ
  rw [fillUp_apply]
  by_cases hy : (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z
  · rw [ite_eq_left hy, hv (Z.erase (y, (0 : Fin 2))), mul_zero]
    have hnot : y ∉ vacant (d := d) Z := by simp [vacant, hy.1]
    rw [vacant_erase_up hy.1 hy.2, Finset.card_insert_of_notMem hnot]
    omega
  · simp [hy]

end FixedU
