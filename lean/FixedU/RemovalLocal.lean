-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RemovalOps
public import FixedU.VacancyCost
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

lemma bilin_cost (A : Op d L) (φ ψ : Vec d L) :
    |(⟪φ, A ψ⟫_ℂ).re| ≤ ‖φ‖ * (onorm (d := d) A * ‖ψ‖) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm φ (A ψ)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap A).le_opNorm ψ) (norm_nonneg φ)

lemma onorm_nonneg (A : Op d L) : 0 ≤ onorm (d := d) A :=
  norm_nonneg (LinearMap.toContinuousLinearMap A)

/-- Local electron number `∑_{x ∈ S} n_x` inside `S`. -/
def localElectrons (S : SetOfSites d L) : Op d L := ∑ x ∈ S, siteNumber x

/-- Local double-occupancy count `∑_{x ∈ S} D_x` inside `S`. -/
def localDoublons (S : SetOfSites d L) : Op d L := ∑ x ∈ S, doubleOp x

/-- Local empty-site count `∑_{x ∈ S} P_{empty,x}` inside `S`. -/
def localVacancies (S : SetOfSites d L) : Op d L := ∑ x ∈ S, emptyOp x

lemma site_vacancy_balance (x : V d L) :
    (emptyOp x : Op d L) = 1 - siteNumber x + doubleOp x := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [empty_apply (d := d), LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
    PiLp.add_apply, PiLp.sub_apply, siteNumber_apply, double_apply (d := d)]
  unfold siteOcc
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;> by_cases h1 : (x, (1 : Fin 2)) ∈ X
  · simp [h0, h1]; ring
  · simp [h0, h1]
  · simp [h0, h1]
  · simp [h0, h1]

/-- Local empty sites are determined by local electron and double-occupancy counts. -/
theorem localVacancies_eq (S : SetOfSites d L) :
    localVacancies S = (S.card : ℂ) • (1 : Op d L) - localElectrons S + localDoublons S := by
  unfold localVacancies localElectrons localDoublons
  simp_rw [site_vacancy_balance (d := d)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ]

theorem commute_localVacancies {S : SetOfSites d L} {A : Op d L}
    (he : Commute A (localElectrons S)) (hd : Commute A (localDoublons S)) :
    Commute A (localVacancies S) := by
  rw [localVacancies_eq]
  exact (((Commute.one_right A).smul_right (S.card : ℂ)).sub_right he).add_right hd

lemma localElectrons_apply (S : SetOfSites d L) (ψ : Vec d L) (X : Occupation d L) :
    localElectrons S ψ X = ((X.filter fun p => p.1 ∈ S).card : ℂ) * ψ X := by
  rw [localElectrons, end_sum_apply]
  simp_rw [siteNumber_apply]
  rw [← Finset.sum_mul]
  congr 1
  have eq : X.filter (fun p => p.1 ∈ S) =
      (S ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p ∈ X) := by
    ext p
    simp [and_comm]
  rw [eq, ← Finset.sum_boole, Finset.sum_product]
  rfl

lemma localDoublons_apply (S : SetOfSites d L) (ψ : Vec d L) (X : Occupation d L) :
    localDoublons S ψ X = ((S ∩ doublons (d := d) X).card : ℂ) * ψ X := by
  rw [localDoublons, end_sum_apply]
  simp_rw [double_apply (d := d)]
  have hfilt : (S.filter fun x => (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X) =
      S ∩ doublons (d := d) X := by
    ext x
    simp [doublons]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]

lemma localVacancies_apply (S : SetOfSites d L) (ψ : Vec d L) (X : Occupation d L) :
    localVacancies S ψ X = ((S ∩ vacant (d := d) X).card : ℂ) * ψ X := by
  rw [localVacancies, end_sum_apply]
  simp_rw [empty_apply (d := d)]
  have hfilt : (S.filter fun x => (x, (0 : Fin 2)) ∉ X ∧ (x, (1 : Fin 2)) ∉ X) =
      S ∩ vacant (d := d) X := by
    ext x
    simp [vacant]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Spectral projector onto basis configurations where the count `f X` equals `k`. -/
def countProj (f : Occupation d L → ℕ) (k : ℕ) : Op d L where
  toFun ψ := WithLp.toLp 2 fun X => if f X = k then ψ X else 0
  map_add' ψ χ := by
    ext X
    by_cases h : f X = k <;> simp [h]
  map_smul' c ψ := by
    ext X
    by_cases h : f X = k <;> simp [h]

lemma countProj_apply (f : Occupation d L → ℕ) (k : ℕ) (ψ : Vec d L) (X : Occupation d L) :
    countProj f k ψ X = if f X = k then ψ X else 0 := rfl

lemma countProj_isSymmetric (f : Occupation d L → ℕ) (k : ℕ) :
    (countProj f k).IsSymmetric := by
  intro ψ χ
  simp only [PiLp.inner_apply, countProj_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs <;> simp

/-- Projector onto basis configurations with `k` doubly occupied sites in `S`. -/
def localDoublonProj (S : SetOfSites d L) (k : ℕ) : Op d L :=
  countProj (fun X => (S ∩ doublons (d := d) X).card) k

/-- Projector onto basis configurations with `k` empty sites in `S`. -/
def localVacancyProj (S : SetOfSites d L) (k : ℕ) : Op d L :=
  countProj (fun X => (S ∩ vacant (d := d) X).card) k

/-- Projector onto basis configurations with `k` electrons in `S`. -/
def localElectronProj (S : SetOfSites d L) (k : ℕ) : Op d L :=
  countProj (fun X => (X.filter fun p => p.1 ∈ S).card) k

theorem commute_countProj_of_commute {f : Occupation d L → ℕ} {N : Op d L}
    (hN : ∀ ψ X, N ψ X = (f X : ℂ) * ψ X) {A : Op d L} (hcomm : Commute A N) (k : ℕ) :
    Commute A (countProj f k) := by
  have hblock : ∀ m : ℕ, ∀ ψ : Vec d L, ∀ X : Occupation d L,
      f X ≠ m → A (countProj f m ψ) X = 0 := by
    intro m ψ X hne
    have heig : N (countProj f m ψ) = (m : ℂ) • countProj f m ψ := by
      ext Y
      rw [hN, PiLp.smul_apply, smul_eq_mul, countProj_apply]
      by_cases hm : f Y = m <;> simp [hm]
    have hA : N (A (countProj f m ψ)) = (m : ℂ) • A (countProj f m ψ) := by
      rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply, heig, map_smul]
    have hX := congrArg (fun v : Vec d L => v X) hA
    change N (A (countProj f m ψ)) X = ((m : ℂ) • A (countProj f m ψ)) X at hX
    rw [hN, PiLp.smul_apply, smul_eq_mul] at hX
    exact (mul_eq_mul_right_iff.mp hX).resolve_left
      (fun h' => hne (Nat.cast_injective (R := ℂ) h'))
  apply LinearMap.ext
  intro ψ
  ext X
  rw [Module.End.mul_apply, Module.End.mul_apply, countProj_apply]
  by_cases hk : f X = k
  · rw [ite_eq_left hk]
    let vals : Finset ℕ := Finset.univ.image f
    have hdecomp : (∑ m ∈ vals, countProj f m) ψ = ψ := by
      ext Y
      rw [end_sum_apply, Finset.sum_eq_single (f Y)]
      · simp [countProj_apply]
      · intro m _ hm
        simp [countProj_apply, Ne.symm hm]
      · intro hnot
        exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ Y)) hnot
    have hAsum : A ((∑ m ∈ vals, countProj f m) ψ) = (∑ m ∈ vals, A * countProj f m) ψ := by
      simp [LinearMap.sum_apply]
    conv_rhs => rw [← hdecomp, hAsum]
    rw [end_sum_apply]
    symm
    refine Finset.sum_eq_single k ?_ ?_
    · intro m _ hmk
      exact hblock m ψ X (fun h => hmk (h.symm.trans hk))
    · intro hnot
      have hmem : f X ∈ vals := Finset.mem_image_of_mem f (Finset.mem_univ X)
      rw [hk] at hmem
      exact absurd hmem hnot
  · rw [ite_eq_right hk]
    exact hblock k ψ X hk

theorem commute_of_commute_countProj {f : Occupation d L → ℕ} {N : Op d L}
    (hN : ∀ ψ X, N ψ X = (f X : ℂ) * ψ X) {A : Op d L}
    (hproj : ∀ k, Commute A (countProj f k)) :
    Commute A N := by
  let vals : Finset ℕ := Finset.univ.image f
  have hsum : N = ∑ k ∈ vals, (k : ℂ) • countProj f k := by
    apply LinearMap.ext
    intro ψ
    ext X
    rw [hN, end_sum_apply, Finset.sum_eq_single (f X)]
    · simp [countProj_apply]
    · intro k _ hk
      simp [countProj_apply, Ne.symm hk]
    · intro hnot
      exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ X)) hnot
  rw [hsum]
  exact Commute.sum_right _ _ _ fun k _ => (hproj k).smul_right (k : ℂ)

theorem commute_localDoublons_iff (S : SetOfSites d L) (A : Op d L) :
    Commute A (localDoublons S) ↔ ∀ k, Commute A (localDoublonProj (d := d) S k) :=
  ⟨commute_countProj_of_commute (localDoublons_apply S),
   commute_of_commute_countProj (localDoublons_apply S)⟩

theorem commute_localVacancies_iff (S : SetOfSites d L) (A : Op d L) :
    Commute A (localVacancies S) ↔ ∀ k, Commute A (localVacancyProj (d := d) S k) :=
  ⟨commute_countProj_of_commute (localVacancies_apply S),
   commute_of_commute_countProj (localVacancies_apply S)⟩

theorem commute_localElectrons_iff (S : SetOfSites d L) (A : Op d L) :
    Commute A (localElectrons S) ↔ ∀ k, Commute A (localElectronProj (d := d) S k) :=
  ⟨commute_countProj_of_commute (localElectrons_apply S),
   commute_of_commute_countProj (localElectrons_apply S)⟩

/-- `A` commutes with all creation and annihilation operators on sites outside `S`. -/
def OutsideCommute (S : SetOfSites d L) (A : Op d L) : Prop :=
  ∀ x : V d L, x ∉ S → ∀ σ : Fin 2,
    Commute A (annihilate (x, σ)) ∧ Commute A (create (x, σ))

theorem outsideCommute_of_symm {S : SetOfSites d L} {A : Op d L} (hA : A.IsSymmetric)
    (h : ∀ x : V d L, x ∉ S → ∀ σ : Fin 2, Commute A (annihilate (x, σ))) :
    OutsideCommute S A := by
  intro x hx σ
  refine ⟨h x hx σ, ?_⟩
  have hst := congrArg star (h x hx σ).eq
  rw [star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
    adjoint_eq_of_isSymmetric hA] at hst
  exact hst.symm

namespace OutsideCommute
variable {S : SetOfSites d L} {A : Op d L}

lemma doubleOp (h : OutsideCommute S A) {x : V d L} (hx : x ∉ S) :
    Commute A (HubbardFerro.doubleOp x) := by
  unfold HubbardFerro.doubleOp
  exact ((h x hx 0).2.mul_right (h x hx 0).1).mul_right
    ((h x hx 1).2.mul_right (h x hx 1).1)

lemma removeDown (h : OutsideCommute S A) {x : V d L} (hx : x ∉ S) :
    Commute A (FixedU.removeDown x) :=
  (h x hx 1).1.mul_right (h.doubleOp hx)

lemma emptyOp (h : OutsideCommute S A) {y : V d L} (hy : y ∉ S) :
    Commute A (HubbardFerro.emptyOp y) := by
  unfold HubbardFerro.emptyOp
  exact ((Commute.one_right A).sub_right ((h y hy 0).2.mul_right (h y hy 0).1)).mul_right
    ((Commute.one_right A).sub_right ((h y hy 1).2.mul_right (h y hy 1).1))

lemma fillUp (h : OutsideCommute S A) {y : V d L} (hy : y ∉ S) :
    Commute A (FixedU.fillUp y) :=
  (h y hy 0).2.mul_right (h.emptyOp hy)

lemma siteNumber (h : OutsideCommute S A) {x : V d L} (hx : x ∉ S) :
    Commute A (HubbardCoexistence.siteNumber x) := by
  unfold HubbardCoexistence.siteNumber
  exact Commute.sum_right _ _ _ fun σ _ => (h x hx σ).2.mul_right (h x hx σ).1

end OutsideCommute

/-- Local doublon conservation inside `S` plus outside CAR commutation implies global `[D, A] = 0`. -/
theorem commute_D_of_local {S : SetOfSites d L} {A : Op d L}
    (hout : OutsideCommute S A) (hd : Commute A (localDoublons S)) :
    Commute (D d L) A := by
  unfold D
  rw [← Finset.sum_add_sum_compl S]
  refine hd.symm.add_left (Commute.sum_left _ _ _ fun x hx => ?_)
  exact (hout.doubleOp (Finset.mem_compl.mp hx)).symm

/-- Single-term energy bound for the doublon-removal step `v_x = c_{x↓} D_x`. -/
theorem term_removeDown_bound (S : SetOfSites d L) (A : Op d L)
    (hout : OutsideCommute S A) (hproj : Commute A (localDoublonProj (d := d) S 0))
    {j : ℕ} {ψ : Vec d L} (hc : Charge (d := d) (j + 1) ψ) :
    (∑ x : V d L, expect A (removeDown x ψ)) - ((j + 1 : ℕ) : ℝ) * expect A ψ ≤
      2 * (S.card : ℝ) * onorm (d := d) A * ∑ z ∈ S, expect (doubleOp z) ψ := by
  have hbase : ((j + 1 : ℕ) : ℝ) * expect A ψ =
      ∑ x : V d L, (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re := by
    have hsum : (∑ x : V d L, (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re) = (⟪ψ, D d L (A ψ)⟫_ℂ).re := by
      simp [D, LinearMap.sum_apply, Complex.re_sum]
    have hcast : ((j + 1 : ℕ) : ℂ) = (((j + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hsum, ← D_isSymmetric ψ (A ψ), charge_eigen hc, hcast, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    rfl
  rw [hbase, ← Finset.sum_sub_distrib]
  have hout_zero : ∀ x : V d L, x ∉ S →
      expect A (removeDown x ψ) - (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re = 0 := by
    intro x hx
    have hcomm : A (removeDown x ψ) = removeDown x (A ψ) :=
      congrArg (fun T : Op d L => T ψ) (hout.removeDown hx).eq
    have hadj : ⟪removeDown x ψ, A (removeDown x ψ)⟫_ℂ = ⟪ψ, doubleOp x (A ψ)⟫_ℂ := by
      rw [hcomm, ← LinearMap.adjoint_inner_right, ← Module.End.mul_apply,
        adjoint_removeDown_mul_self]
    rw [expect, hadj, sub_self]
  have hsub : (∑ x : V d L, (expect A (removeDown x ψ) - (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re)) =
      ∑ x ∈ S, (expect A (removeDown x ψ) - (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hout_zero x hx
  rw [hsub]
  let P : Op d L := localDoublonProj (d := d) S 0
  let Q : Op d L := 1 - P
  have hQ_apply : ∀ (φ : Vec d L) (X : Occupation d L),
      Q φ X = if (S ∩ doublons (d := d) X).card = 0 then 0 else φ X := by
    intro φ X
    change φ X - P φ X = _
    dsimp only [P]
    rw [localDoublonProj, countProj_apply]
    split_ifs <;> simp
  have hQ_symm : Q.IsSymmetric := LinearMap.IsSymmetric.one.sub (countProj_isSymmetric _ 0)
  have hAQ : Commute A Q := (Commute.one_right A).sub_right hproj
  have hper : ∀ x ∈ S,
      expect A (removeDown x ψ) - (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re ≤
        2 * onorm (d := d) A * ‖Q ψ‖ ^ 2 := by
    intro x hx
    have hvQ : removeDown x ψ = removeDown x (Q ψ) := by
      ext Y
      rw [removeDown_apply, removeDown_apply]
      by_cases hY : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
      · rw [ite_eq_left hY, ite_eq_left hY, hQ_apply]
        have hmem : x ∈ S ∩ doublons (d := d) (insert (x, (1 : Fin 2)) Y) := by
          rw [Finset.mem_inter, doublons_insert_down hY.1 hY.2]
          exact ⟨hx, Finset.mem_insert_self _ _⟩
        have hne : (S ∩ doublons (d := d) (insert (x, (1 : Fin 2)) Y)).card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          exact Finset.notMem_empty x hmem
        rw [ite_eq_right hne]
      · simp [hY]
    have hdQ : doubleOp x ψ = Q (doubleOp x (Q ψ)) := by
      ext Z
      rw [hQ_apply, double_apply (d := d), double_apply (d := d), hQ_apply]
      by_cases hZ : (x, (0 : Fin 2)) ∈ Z ∧ (x, (1 : Fin 2)) ∈ Z
      · have hmem : x ∈ S ∩ doublons (d := d) Z := by
          simp [doublons, hx, hZ.1, hZ.2]
        have hne : (S ∩ doublons (d := d) Z).card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          exact Finset.notMem_empty x hmem
        simp [hZ, hne]
      · simp [hZ]
    have hb1 : expect A (removeDown x ψ) ≤ onorm (d := d) A * ‖Q ψ‖ ^ 2 := by
      rw [hvQ]
      have hu := (le_abs_self _).trans (unit_cost (d := d) A (removeDown x (Q ψ)))
      have hn : ‖removeDown x (Q ψ)‖ ^ 2 ≤ ‖Q ψ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_removeDown_le x (Q ψ)) 2
      exact hu.trans (mul_le_mul_of_nonneg_left hn (onorm_nonneg A))
    have heq2 : ⟪ψ, doubleOp x (A ψ)⟫_ℂ = ⟪doubleOp x (Q ψ), A (Q ψ)⟫_ℂ := by
      have hQA : Q (A ψ) = A (Q ψ) := congrArg (fun T : Op d L => T ψ) hAQ.symm.eq
      rw [← doubleOp_isSymmetric x ψ (A ψ), hdQ, hQ_symm (doubleOp x (Q ψ)) (A ψ), hQA]
    have hb2 : -(⟪ψ, doubleOp x (A ψ)⟫_ℂ).re ≤ onorm (d := d) A * ‖Q ψ‖ ^ 2 := by
      rw [heq2]
      have hu := (neg_le_abs _).trans (bilin_cost (d := d) A (doubleOp x (Q ψ)) (Q ψ))
      have hn : ‖doubleOp x (Q ψ)‖ * (onorm (d := d) A * ‖Q ψ‖) ≤
          ‖Q ψ‖ * (onorm (d := d) A * ‖Q ψ‖) :=
        mul_le_mul_of_nonneg_right (norm_doubleOp_le x (Q ψ))
          (mul_nonneg (onorm_nonneg A) (norm_nonneg (Q ψ)))
      linarith [hu.trans hn, show ‖Q ψ‖ * (onorm (d := d) A * ‖Q ψ‖) =
        onorm (d := d) A * ‖Q ψ‖ ^ 2 by ring]
    linarith only [hb1, hb2]
  have hQ_norm : ‖Q ψ‖ ^ 2 ≤ ∑ z ∈ S, expect (doubleOp z) ψ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [doubleOp_expect_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [hQ_apply]
    have hnn : ∀ z ∈ S, (0 : ℝ) ≤ if z ∈ doublons (d := d) X then ‖ψ X‖ ^ 2 else 0 :=
      fun _ _ => by split_ifs <;> positivity
    by_cases h0 : (S ∩ doublons (d := d) X).card = 0
    · rw [ite_eq_left h0, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hzS : z ∈ S := (Finset.mem_inter.mp hz).1
      have hzD : z ∈ doublons (d := d) X := (Finset.mem_inter.mp hz).2
      rw [ite_eq_right h0]
      simpa only [ite_eq_left hzD] using Finset.single_le_sum hnn hzS
  calc
    ∑ x ∈ S, (expect A (removeDown x ψ) - (⟪ψ, doubleOp x (A ψ)⟫_ℂ).re)
      ≤ ∑ _x ∈ S, (2 * onorm (d := d) A * ‖Q ψ‖ ^ 2) := Finset.sum_le_sum hper
    _ = 2 * (S.card : ℝ) * onorm (d := d) A * ‖Q ψ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * (S.card : ℝ) * onorm (d := d) A * ∑ z ∈ S, expect (doubleOp z) ψ :=
        mul_le_mul_of_nonneg_left hQ_norm
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (onorm_nonneg A))

/-- Single-term energy bound for the empty-site filling step `w_y = c†_{y↑} P_{empty,y}`. -/
theorem term_fillUp_bound (S : SetOfSites d L) (A : Op d L)
    (hout : OutsideCommute S A) (hproj : Commute A (localVacancyProj (d := d) S 0))
    {m : ℕ} {χ : Vec d L} (hv : Vacancy (d := d) (m + 1) χ) :
    (∑ y : V d L, expect A (fillUp y χ)) - ((m + 1 : ℕ) : ℝ) * expect A χ ≤
      2 * (S.card : ℝ) * onorm (d := d) A * ∑ z ∈ S, expect (emptyOp z) χ := by
  have hbase : ((m + 1 : ℕ) : ℝ) * expect A χ =
      ∑ y : V d L, (⟪χ, emptyOp y (A χ)⟫_ℂ).re := by
    have hsum : (∑ y : V d L, (⟪χ, emptyOp y (A χ)⟫_ℂ).re) = (⟪χ, E d L (A χ)⟫_ℂ).re := by
      simp [E, LinearMap.sum_apply, Complex.re_sum]
    have hcast : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hsum, ← E_isSymmetric χ (A χ), vacancy_eigen hv, hcast, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    rfl
  rw [hbase, ← Finset.sum_sub_distrib]
  have hout_zero : ∀ y : V d L, y ∉ S →
      expect A (fillUp y χ) - (⟪χ, emptyOp y (A χ)⟫_ℂ).re = 0 := by
    intro y hy
    have hcomm : A (fillUp y χ) = fillUp y (A χ) :=
      congrArg (fun T : Op d L => T χ) (hout.fillUp hy).eq
    have hadj : ⟪fillUp y χ, A (fillUp y χ)⟫_ℂ = ⟪χ, emptyOp y (A χ)⟫_ℂ := by
      rw [hcomm, ← LinearMap.adjoint_inner_right, ← Module.End.mul_apply,
        adjoint_fillUp_mul_self]
    rw [expect, hadj, sub_self]
  have hsub : (∑ y : V d L, (expect A (fillUp y χ) - (⟪χ, emptyOp y (A χ)⟫_ℂ).re)) =
      ∑ y ∈ S, (expect A (fillUp y χ) - (⟪χ, emptyOp y (A χ)⟫_ℂ).re) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hout_zero y hy
  rw [hsub]
  let P : Op d L := localVacancyProj (d := d) S 0
  let Q : Op d L := 1 - P
  have hQ_apply : ∀ (φ : Vec d L) (X : Occupation d L),
      Q φ X = if (S ∩ vacant (d := d) X).card = 0 then 0 else φ X := by
    intro φ X
    change φ X - P φ X = _
    dsimp only [P]
    rw [localVacancyProj, countProj_apply]
    split_ifs <;> simp
  have hQ_symm : Q.IsSymmetric := LinearMap.IsSymmetric.one.sub (countProj_isSymmetric _ 0)
  have hAQ : Commute A Q := (Commute.one_right A).sub_right hproj
  have hper : ∀ y ∈ S,
      expect A (fillUp y χ) - (⟪χ, emptyOp y (A χ)⟫_ℂ).re ≤
        2 * onorm (d := d) A * ‖Q χ‖ ^ 2 := by
    intro y hy
    have hwQ : fillUp y χ = fillUp y (Q χ) := by
      ext Z
      rw [fillUp_apply, fillUp_apply]
      by_cases hZ : (y, (0 : Fin 2)) ∈ Z ∧ (y, (1 : Fin 2)) ∉ Z
      · rw [ite_eq_left hZ, ite_eq_left hZ, hQ_apply]
        have hmem : y ∈ S ∩ vacant (d := d) (Z.erase (y, (0 : Fin 2))) := by
          rw [Finset.mem_inter, vacant_erase_up hZ.1 hZ.2]
          exact ⟨hy, Finset.mem_insert_self _ _⟩
        have hne : (S ∩ vacant (d := d) (Z.erase (y, (0 : Fin 2)))).card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          exact Finset.notMem_empty y hmem
        rw [ite_eq_right hne]
      · simp [hZ]
    have heQ : emptyOp y χ = Q (emptyOp y (Q χ)) := by
      ext X
      rw [hQ_apply, empty_apply (d := d), empty_apply (d := d), hQ_apply]
      by_cases hX : (y, (0 : Fin 2)) ∉ X ∧ (y, (1 : Fin 2)) ∉ X
      · have hmem : y ∈ S ∩ vacant (d := d) X := by
          simp [vacant, hy, hX.1, hX.2]
        have hne : (S ∩ vacant (d := d) X).card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          exact Finset.notMem_empty y hmem
        simp [hX, hne]
      · simp [hX]
    have hb1 : expect A (fillUp y χ) ≤ onorm (d := d) A * ‖Q χ‖ ^ 2 := by
      rw [hwQ]
      have hu := (le_abs_self _).trans (unit_cost (d := d) A (fillUp y (Q χ)))
      have hn : ‖fillUp y (Q χ)‖ ^ 2 ≤ ‖Q χ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fillUp_le y (Q χ)) 2
      exact hu.trans (mul_le_mul_of_nonneg_left hn (onorm_nonneg A))
    have heq2 : ⟪χ, emptyOp y (A χ)⟫_ℂ = ⟪emptyOp y (Q χ), A (Q χ)⟫_ℂ := by
      have hQA : Q (A χ) = A (Q χ) := congrArg (fun T : Op d L => T χ) hAQ.symm.eq
      rw [← emptyOp_isSymmetric y χ (A χ), heQ, hQ_symm (emptyOp y (Q χ)) (A χ), hQA]
    have hb2 : -(⟪χ, emptyOp y (A χ)⟫_ℂ).re ≤ onorm (d := d) A * ‖Q χ‖ ^ 2 := by
      rw [heq2]
      have hu := (neg_le_abs _).trans (bilin_cost (d := d) A (emptyOp y (Q χ)) (Q χ))
      have hn : ‖emptyOp y (Q χ)‖ * (onorm (d := d) A * ‖Q χ‖) ≤
          ‖Q χ‖ * (onorm (d := d) A * ‖Q χ‖) :=
        mul_le_mul_of_nonneg_right (norm_emptyOp_le y (Q χ))
          (mul_nonneg (onorm_nonneg A) (norm_nonneg (Q χ)))
      linarith [hu.trans hn, show ‖Q χ‖ * (onorm (d := d) A * ‖Q χ‖) =
        onorm (d := d) A * ‖Q χ‖ ^ 2 by ring]
    linarith only [hb1, hb2]
  have hQ_norm : ‖Q χ‖ ^ 2 ≤ ∑ z ∈ S, expect (emptyOp z) χ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [emptyOp_expect_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [hQ_apply]
    have hnn : ∀ z ∈ S, (0 : ℝ) ≤ if z ∈ vacant (d := d) X then ‖χ X‖ ^ 2 else 0 :=
      fun _ _ => by split_ifs <;> positivity
    by_cases h0 : (S ∩ vacant (d := d) X).card = 0
    · rw [ite_eq_left h0, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hzS : z ∈ S := (Finset.mem_inter.mp hz).1
      have hzV : z ∈ vacant (d := d) X := (Finset.mem_inter.mp hz).2
      rw [ite_eq_right h0]
      simpa only [ite_eq_left hzV] using Finset.single_le_sum hnn hzS
  calc
    ∑ y ∈ S, (expect A (fillUp y χ) - (⟪χ, emptyOp y (A χ)⟫_ℂ).re)
      ≤ ∑ _y ∈ S, (2 * onorm (d := d) A * ‖Q χ‖ ^ 2) := Finset.sum_le_sum hper
    _ = 2 * (S.card : ℝ) * onorm (d := d) A * ‖Q χ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * (S.card : ℝ) * onorm (d := d) A * ∑ z ∈ S, expect (emptyOp z) χ :=
        mul_le_mul_of_nonneg_left hQ_norm
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (onorm_nonneg A))

/-- Weighted component `(j + 1)^{-1/2} v_x ψ` after removing one spin-down doublon electron. -/
def removeComponent (j : ℕ) (x : V d L) (ψ : Vec d L) : Vec d L :=
  (((Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • removeDown x ψ

/-- Weighted component `(m + 1)^{-1/2} w_y χ` after filling one empty site with spin up. -/
def fillComponent (m : ℕ) (y : V d L) (χ : Vec d L) : Vec d L :=
  (((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • fillUp y χ

lemma expect_smul_real (A : Op d L) (a : ℝ) (ψ : Vec d L) :
    expect A ((a : ℂ) • ψ) = a ^ 2 * expect A ψ := by
  unfold expect
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma inv_sqrt_nat_succ_sq (n : ℕ) :
    ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg (n + 1))]

theorem sum_norm_sq_removeComponent {j : ℕ} {ψ : Vec d L}
    (hc : Charge (d := d) (j + 1) ψ) :
    (∑ x : V d L, ‖removeComponent j x ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hterm : ∀ x : V d L, ‖removeComponent j x ψ‖ ^ 2 =
      (((j + 1 : ℕ) : ℝ))⁻¹ * ‖removeDown x ψ‖ ^ 2 := by
    intro x
    rw [removeComponent, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_sqrt_nat_succ_sq]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_norm_sq_removeDown, d_charge hc, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

theorem sum_norm_sq_fillComponent {m : ℕ} {χ : Vec d L}
    (hv : Vacancy (d := d) (m + 1) χ) :
    (∑ y : V d L, ‖fillComponent m y χ‖ ^ 2) = ‖χ‖ ^ 2 := by
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hterm : ∀ y : V d L, ‖fillComponent m y χ‖ ^ 2 =
      (((m + 1 : ℕ) : ℝ))⁻¹ * ‖fillUp y χ‖ ^ 2 := by
    intro y
    rw [fillComponent, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_sqrt_nat_succ_sq]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_norm_sq_fillUp, e_vacancy hv, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

/-- Step (a) energy bound by summation over `S` with minimal local projector hypothesis. -/
theorem sum_expect_removeComponent_le (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (M : ℝ) (hW : W_tot = ∑ S : SetOfSites d L, W S)
    (hout : ∀ S, OutsideCommute S (W S))
    (hproj : ∀ S, Commute (W S) (localDoublonProj (d := d) S 0))
    (hmom : ∀ y : V d L,
      (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ M)
    {j : ℕ} {ψ : Vec d L} (hc : Charge (d := d) (j + 1) ψ) :
    (∑ x : V d L, expect W_tot (removeComponent j x ψ)) ≤ expect W_tot ψ + 2 * M * ‖ψ‖ ^ 2 := by
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hexp_sum : ∀ φ : Vec d L, expect W_tot φ = ∑ S : SetOfSites d L, expect (W S) φ := by
    intro φ
    simp [hW, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have hunw : (∑ x : V d L, expect W_tot (removeDown x ψ)) - ((j + 1 : ℕ) : ℝ) * expect W_tot ψ ≤
      2 * M * (((j + 1 : ℕ) : ℝ) * ‖ψ‖ ^ 2) := by
    simp_rw [hexp_sum]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep := Finset.sum_le_sum (s := Finset.univ) fun S _ =>
      term_removeDown_bound S (W S) (hout S) (hproj S) hc
    have hswap : (∑ S : SetOfSites d L, 2 * (S.card : ℝ) * onorm (d := d) (W S) *
        ∑ z ∈ S, expect (doubleOp z) ψ) =
        2 * ∑ z : V d L, expect (doubleOp z) ψ *
          (∑ S : SetOfSites d L, if z ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) := by
      have h1 : ∀ S : SetOfSites d L,
          2 * (S.card : ℝ) * onorm (d := d) (W S) * (∑ z ∈ S, expect (doubleOp z) ψ) =
          ∑ z : V d L, if z ∈ S then
            2 * (S.card : ℝ) * onorm (d := d) (W S) * expect (doubleOp z) ψ else 0 := by
        intro S
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (· ∈ S) = S := by ext z; simp
        rw [hf]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    have hbound : 2 * (∑ z : V d L, expect (doubleOp z) ψ *
        (∑ S : SetOfSites d L, if z ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0)) ≤
        2 * (∑ z : V d L, expect (doubleOp z) ψ * M) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (hmom z) (doubleOp_expect_nonneg z ψ)
    have hD : (∑ z : V d L, expect (doubleOp z) ψ * M) = M * expect (D d L) ψ := by
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      simp [D, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    rw [hswap] at hstep
    rw [hD, d_charge hc] at hbound
    linarith only [hstep, hbound]
  have hsc : (∑ x : V d L, expect W_tot (removeComponent j x ψ)) =
      (((j + 1 : ℕ) : ℝ))⁻¹ * ∑ x : V d L, expect W_tot (removeDown x ψ) := by
    simp_rw [removeComponent, expect_smul_real, inv_sqrt_nat_succ_sq]
    rw [← Finset.mul_sum]
  rw [hsc, inv_mul_eq_div, div_le_iff₀ hpos]
  linarith only [hunw]

/-- Step (b) energy bound by summation over `S` with minimal local projector hypothesis. -/
theorem sum_expect_fillComponent_le (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (M : ℝ) (hW : W_tot = ∑ S : SetOfSites d L, W S)
    (hout : ∀ S, OutsideCommute S (W S))
    (hproj : ∀ S, Commute (W S) (localVacancyProj (d := d) S 0))
    (hmom : ∀ y : V d L,
      (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ M)
    {m : ℕ} {χ : Vec d L} (hv : Vacancy (d := d) (m + 1) χ) :
    (∑ y : V d L, expect W_tot (fillComponent m y χ)) ≤ expect W_tot χ + 2 * M * ‖χ‖ ^ 2 := by
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hexp_sum : ∀ φ : Vec d L, expect W_tot φ = ∑ S : SetOfSites d L, expect (W S) φ := by
    intro φ
    simp [hW, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have hunw : (∑ y : V d L, expect W_tot (fillUp y χ)) - ((m + 1 : ℕ) : ℝ) * expect W_tot χ ≤
      2 * M * (((m + 1 : ℕ) : ℝ) * ‖χ‖ ^ 2) := by
    simp_rw [hexp_sum]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep := Finset.sum_le_sum (s := Finset.univ) fun S _ =>
      term_fillUp_bound S (W S) (hout S) (hproj S) hv
    have hswap : (∑ S : SetOfSites d L, 2 * (S.card : ℝ) * onorm (d := d) (W S) *
        ∑ z ∈ S, expect (emptyOp z) χ) =
        2 * ∑ z : V d L, expect (emptyOp z) χ *
          (∑ S : SetOfSites d L, if z ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) := by
      have h1 : ∀ S : SetOfSites d L,
          2 * (S.card : ℝ) * onorm (d := d) (W S) * (∑ z ∈ S, expect (emptyOp z) χ) =
          ∑ z : V d L, if z ∈ S then
            2 * (S.card : ℝ) * onorm (d := d) (W S) * expect (emptyOp z) χ else 0 := by
        intro S
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (· ∈ S) = S := by ext z; simp
        rw [hf]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    have hbound : 2 * (∑ z : V d L, expect (emptyOp z) χ *
        (∑ S : SetOfSites d L, if z ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0)) ≤
        2 * (∑ z : V d L, expect (emptyOp z) χ * M) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (hmom z) (emptyOp_expect_nonneg z χ)
    have hE : (∑ z : V d L, expect (emptyOp z) χ * M) = M * expect (E d L) χ := by
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      simp [E, expect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    rw [hswap] at hstep
    rw [hE, e_vacancy hv] at hbound
    linarith only [hstep, hbound]
  have hsc : (∑ y : V d L, expect W_tot (fillComponent m y χ)) =
      (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ y : V d L, expect W_tot (fillUp y χ) := by
    simp_rw [fillComponent, expect_smul_real, inv_sqrt_nat_succ_sq]
    rw [← Finset.mul_sum]
  rw [hsc, inv_mul_eq_div, div_le_iff₀ hpos]
  linarith only [hunw]

end FixedU
