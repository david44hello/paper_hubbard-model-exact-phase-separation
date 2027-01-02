-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BeforeCut
public import FixedU.LocalCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
open HubbardCoexistence.Phys

section HilbertExponential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a skew-adjoint continuous linear operator `S` on a complex Hilbert space and `t : ℝ`,
`exp((t : ℂ) • S)` is unitary. -/
theorem exp_ofReal_smul_mem_unitary {S : H →L[ℂ] H} (hS : star S = -S) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • S) ∈ unitary (H →L[ℂ] H) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, RCLike.star_def, Complex.conj_ofReal, hS, smul_neg]

/-- For a skew-adjoint continuous linear operator `S` on a complex Hilbert space and `t : ℝ`,
`exp(t • S)` is unitary. -/
theorem exp_smul_mem_unitary {S : H →L[ℂ] H} (hS : star S = -S) (t : ℝ) :
    NormedSpace.exp (t • S) ∈ unitary (H →L[ℂ] H) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact exp_ofReal_smul_mem_unitary hS t

/-- Every real flow `exp(t • S)` of a skew-adjoint operator `S` is isometric. -/
theorem norm_exp_smul_apply {S : H →L[ℂ] H} (hS : star S = -S) (t : ℝ) (ψ : H) :
    ‖NormedSpace.exp (t • S) ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (exp_smul_mem_unitary hS t) ψ

theorem norm_exp_ofReal_smul_le_one {S : H →L[ℂ] H} (hS : star S = -S) (t : ℝ) :
    ‖NormedSpace.exp ((t : ℂ) • S)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (exp_ofReal_smul_mem_unitary hS t) ψ, one_mul]

theorem norm_exp_smul_le_one {S : H →L[ℂ] H} (hS : star S = -S) (t : ℝ) :
    ‖NormedSpace.exp (t • S)‖ ≤ 1 := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact norm_exp_ofReal_smul_le_one hS t

theorem exp_mem_unitary {S : H →L[ℂ] H} (hS : star S = -S) :
    NormedSpace.exp S ∈ unitary (H →L[ℂ] H) := by
  simpa only [one_smul] using exp_smul_mem_unitary hS 1

theorem norm_exp_apply {S : H →L[ℂ] H} (hS : star S = -S) (ψ : H) :
    ‖NormedSpace.exp S ψ‖ = ‖ψ‖ := by
  simpa only [one_smul] using norm_exp_smul_apply hS 1 ψ

theorem norm_exp_le_one {S : H →L[ℂ] H} (hS : star S = -S) :
    ‖NormedSpace.exp S‖ ≤ 1 := by
  simpa only [one_smul] using norm_exp_smul_le_one hS 1

/-- Differentiating `t ↦ exp(t S) T exp(-t S)` on `[0, 1]` bounds the commutator
`‖exp(S) T - T exp(S)‖ ≤ ‖S T - T S‖` for any skew-adjoint `S`. -/
theorem norm_exp_commutator_le {S T : H →L[ℂ] H} (hS : star S = -S) :
    ‖NormedSpace.exp S * T - T * NormedSpace.exp S‖ ≤ ‖S * T - T * S‖ := by
  have hnegS : star (-S) = -(-S) := by rw [star_neg, hS]
  let G : ℂ → H →L[ℂ] H := fun w =>
    (NormedSpace.exp (w • S) * T) * NormedSpace.exp (w • (-S))
  let G' : ℂ → H →L[ℂ] H := fun w =>
    NormedSpace.exp (w • S) * (S * T - T * S) * NormedSpace.exp (w • (-S))
  have hG : ∀ w : ℂ, HasDerivAt G (G' w) w := fun w => by
    have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • S) * T)
        ((NormedSpace.exp (w • S) * S) * T) w :=
      (hasDerivAt_exp_smul_const S w).mul_const T
    have h2 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (-S)))
        ((-S) * NormedSpace.exp (w • (-S))) w :=
      hasDerivAt_exp_smul_const' (-S) w
    convert h1.mul h2 using 1
    dsimp only [G']
    rw [neg_mul, mul_neg, ← sub_eq_add_neg]
    simp only [mul_sub, sub_mul, mul_assoc]
  let g : ℝ → H →L[ℂ] H := fun t => G (Complex.ofRealCLM t)
  let g' : ℝ → H →L[ℂ] H := fun t => G' (Complex.ofRealCLM t)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hcomp := HasDerivAt.scomp t (hG (Complex.ofRealCLM t))
      (Complex.ofRealCLM.hasDerivAt (x := t))
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ ‖S * T - T * S‖ := by
    intro t _
    dsimp only [g', G']
    rw [Complex.ofRealCLM_apply]
    have ha : ‖NormedSpace.exp ((t : ℂ) • S)‖ ≤ 1 := norm_exp_ofReal_smul_le_one hS t
    have hb : ‖NormedSpace.exp ((t : ℂ) • (-S))‖ ≤ 1 := norm_exp_ofReal_smul_le_one hnegS t
    calc ‖NormedSpace.exp ((t : ℂ) • S) * (S * T - T * S) *
            NormedSpace.exp ((t : ℂ) • (-S))‖
        ≤ ‖NormedSpace.exp ((t : ℂ) • S) * (S * T - T * S)‖ *
            ‖NormedSpace.exp ((t : ℂ) • (-S))‖ := norm_mul_le _ _
      _ ≤ ‖NormedSpace.exp ((t : ℂ) • S) * (S * T - T * S)‖ * 1 :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖NormedSpace.exp ((t : ℂ) • S) * (S * T - T * S)‖ := mul_one _
      _ ≤ ‖NormedSpace.exp ((t : ℂ) • S)‖ * ‖S * T - T * S‖ := norm_mul_le _ _
      _ ≤ 1 * ‖S * T - T * S‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖S * T - T * S‖ := one_mul _
  have hmvt : ‖g 1 - g 0‖ ≤ ‖S * T - T * S‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbound
  have hg1 : g 1 = (NormedSpace.exp S * T) * NormedSpace.exp (-S) := by
    dsimp only [g, G]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
  have hg0 : g 0 = T := by
    dsimp only [g, G]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_one]
  have hinv : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
    let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hident : (g 1 - g 0) * NormedSpace.exp S =
      NormedSpace.exp S * T - T * NormedSpace.exp S := by
    rw [hg1, hg0, sub_mul, mul_assoc (NormedSpace.exp S * T), hinv, mul_one]
  calc ‖NormedSpace.exp S * T - T * NormedSpace.exp S‖
      = ‖(g 1 - g 0) * NormedSpace.exp S‖ := by rw [hident]
    _ ≤ ‖g 1 - g 0‖ * ‖NormedSpace.exp S‖ := norm_mul_le _ _
    _ ≤ ‖g 1 - g 0‖ * 1 := mul_le_mul_of_nonneg_left (norm_exp_le_one hS) (norm_nonneg _)
    _ = ‖g 1 - g 0‖ := mul_one _
    _ ≤ ‖S * T - T * S‖ := hmvt

end HilbertExponential

section SiteNumberBounds
variable {d : Dim} {L : ℕ} [NeZero L]

lemma toCLM_mul (A B : Op d L) :
    LinearMap.toContinuousLinearMap (A * B) =
      LinearMap.toContinuousLinearMap A * LinearMap.toContinuousLinearMap B := by
  ext ψ
  rfl

lemma star_toCLM_of_adjoint_eq_neg {A : Op d L} (hA : LinearMap.adjoint A = -A) :
    star (LinearMap.toContinuousLinearMap A) = -LinearMap.toContinuousLinearMap A := by
  rw [ContinuousLinearMap.star_eq_adjoint, ← LinearMap.adjoint_toContinuousLinearMap, hA, map_neg]

lemma adjoint_total_eq_neg {A : BeforeCut.Family d L}
    (hA : ∀ S, LinearMap.adjoint (A S) = -(A S)) :
    LinearMap.adjoint (BeforeCut.total A) = -BeforeCut.total A := by
  unfold BeforeCut.total
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun S _ => hA S

lemma star_toCLM_total_eq_neg {A : BeforeCut.Family d L}
    (hA : ∀ S, LinearMap.adjoint (A S) = -(A S)) :
    star (LinearMap.toContinuousLinearMap (BeforeCut.total A)) =
      -LinearMap.toContinuousLinearMap (BeforeCut.total A) :=
  star_toCLM_of_adjoint_eq_neg (adjoint_total_eq_neg hA)

/-- The single-site electron number operator `n_x = n_{x↑} + n_{x↓}` has operator norm at most `2`. -/
theorem onorm_siteNumber_le (x : V d L) : onorm (d := d) (siteNumber x) ≤ 2 := by
  have hsum : onorm (d := d) (siteNumber x) ≤
      ∑ σ : Fin 2, onorm (d := d) (create (x, σ) * annihilate (x, σ)) := by
    unfold onorm HubbardCoexistence.siteNumber
    rw [map_sum]
    exact norm_sum_le _ _
  refine hsum.trans ?_
  have hσ : ∀ σ : Fin 2, onorm (d := d) (create (x, σ) * annihilate (x, σ)) ≤ 1 := fun σ => by
    refine (onorm_mul_le _ _).trans ?_
    nlinarith [onorm_create_le (x, σ), onorm_annihilate_le (x, σ),
      onorm_nonneg (create (x, σ)), onorm_nonneg (annihilate (x, σ))]
  rw [Fin.sum_univ_two]
  linarith [hσ 0, hσ 1]

lemma onorm_commutator_siteNumber_le (B : Op d L) (x : V d L) :
    onorm (d := d) (B * siteNumber x - siteNumber x * B) ≤ 4 * onorm (d := d) B := by
  have hsub : onorm (d := d) (B * siteNumber x - siteNumber x * B) ≤
      onorm (d := d) (B * siteNumber x) + onorm (d := d) (siteNumber x * B) := by
    unfold onorm
    rw [map_sub]
    exact norm_sub_le _ _
  have h1 : onorm (d := d) (B * siteNumber x) ≤ 2 * onorm (d := d) B := by
    refine (onorm_mul_le B (siteNumber x)).trans ?_
    nlinarith [onorm_siteNumber_le x, onorm_nonneg B]
  have h2 : onorm (d := d) (siteNumber x * B) ≤ 2 * onorm (d := d) B := by
    refine (onorm_mul_le (siteNumber x) B).trans ?_
    nlinarith [onorm_siteNumber_le x, onorm_nonneg B]
  linarith

/-- Terms touching `x` have total operator norm at most `BeforeCut.weight κ A` when `κ ≥ 0`. -/
theorem sum_touching_onorm_le_weight {κ : ℝ} (hκ : 0 ≤ κ) (A : BeforeCut.Family d L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (A S) else 0) ≤
      BeforeCut.weight κ A := by
  have hle : (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (A S) else 0) ≤
      ∑ S : SetOfSites d L,
        if x ∈ S then Real.exp (κ * S.card) * onorm (d := d) (A S) else 0 := by
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hx
    · have hexp : 1 ≤ Real.exp (κ * S.card) :=
        Real.one_le_exp (mul_nonneg hκ (Nat.cast_nonneg S.card))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (onorm_nonneg (A S))
    · exact le_rfl
  exact hle.trans (Finset.le_sup'
    (fun y : V d L => ∑ S : SetOfSites d L,
      if y ∈ S then Real.exp (κ * S.card) * onorm (d := d) (A S) else 0)
    (Finset.mem_univ x))

/-- For a local family `A`, all terms with `x ∉ S` commute with `siteNumber x`. -/
theorem total_commutator_siteNumber_eq {A : BeforeCut.Family d L} (hloc : BeforeCut.Local A)
    (x : V d L) :
    BeforeCut.total A * siteNumber x - siteNumber x * BeforeCut.total A =
      ∑ S : SetOfSites d L, if x ∈ S then A S * siteNumber x - siteNumber x * A S else 0 := by
  unfold BeforeCut.total
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    exact sub_eq_zero.mpr ((hloc S).2.1.siteNumber hx).eq

/-- Commutator bound `‖[total A, siteNumber x]‖ ≤ 4 * weight κ A` for local `A` and `κ ≥ 0`. -/
theorem onorm_total_commutator_siteNumber_le {κ : ℝ} (hκ : 0 ≤ κ)
    {A : BeforeCut.Family d L} (hloc : BeforeCut.Local A) (x : V d L) :
    onorm (d := d) (BeforeCut.total A * siteNumber x - siteNumber x * BeforeCut.total A) ≤
      4 * BeforeCut.weight κ A := by
  rw [total_commutator_siteNumber_eq hloc x]
  have hsum : onorm (d := d)
      (∑ S : SetOfSites d L, if x ∈ S then A S * siteNumber x - siteNumber x * A S else 0) ≤
      ∑ S : SetOfSites d L,
        onorm (d := d) (if x ∈ S then A S * siteNumber x - siteNumber x * A S else 0) := by
    unfold onorm
    rw [map_sum]
    exact norm_sum_le _ _
  refine hsum.trans ?_
  have hterm : (∑ S : SetOfSites d L,
      onorm (d := d) (if x ∈ S then A S * siteNumber x - siteNumber x * A S else 0)) ≤
      ∑ S : SetOfSites d L, if x ∈ S then 4 * onorm (d := d) (A S) else 0 := by
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      exact onorm_commutator_siteNumber_le (A S) x
    · simp [hx, onorm]
  refine hterm.trans ?_
  have hpull : (∑ S : SetOfSites d L, if x ∈ S then 4 * onorm (d := d) (A S) else 0) =
      4 * ∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (A S) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (sum_touching_onorm_le_weight hκ A x) (by norm_num)

end SiteNumberBounds

section UnitaryProductBounds
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Every partial product `unitaryProduct A n` of skew-adjoint families is unitary. -/
theorem unitaryProduct_mem_unitary {A : ℕ → BeforeCut.Family d L} {n : ℕ}
    (hskew : ∀ j ≤ n, ∀ S, LinearMap.adjoint (A j S) = -(A j S)) :
    BeforeCut.unitaryProduct A n ∈ unitary (Vec d L →L[ℂ] Vec d L) := by
  have : CompleteSpace (Vec d L) := FiniteDimensional.complete ℂ (Vec d L)
  induction n with
  | zero =>
    exact exp_mem_unitary (star_toCLM_total_eq_neg (hskew 0 le_rfl))
  | succ k ih =>
    unfold BeforeCut.unitaryProduct
    exact mul_mem
      (exp_mem_unitary (star_toCLM_total_eq_neg (hskew (k + 1) le_rfl)))
      (ih fun j hj => hskew j (Nat.le_succ_of_le hj))

theorem norm_unitaryProduct_apply {A : ℕ → BeforeCut.Family d L} {n : ℕ}
    (hskew : ∀ j ≤ n, ∀ S, LinearMap.adjoint (A j S) = -(A j S)) (ψ : Vec d L) :
    ‖BeforeCut.unitaryProduct A n ψ‖ = ‖ψ‖ := by
  have : CompleteSpace (Vec d L) := FiniteDimensional.complete ℂ (Vec d L)
  exact ContinuousLinearMap.norm_map_of_mem_unitary (unitaryProduct_mem_unitary hskew) ψ

theorem norm_unitaryProduct_le_one {A : ℕ → BeforeCut.Family d L} {n : ℕ}
    (hskew : ∀ j ≤ n, ∀ S, LinearMap.adjoint (A j S) = -(A j S)) :
    ‖BeforeCut.unitaryProduct A n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [norm_unitaryProduct_apply hskew ψ, one_mul]

/-- Lossless telescopic bound for the commutator of `unitaryProduct A n` with any operator `T`. -/
theorem norm_unitaryProduct_commutator_le {A : ℕ → BeforeCut.Family d L} {n : ℕ}
    (hskew : ∀ j ≤ n, ∀ S, LinearMap.adjoint (A j S) = -(A j S))
    (T : Vec d L →L[ℂ] Vec d L) :
    ‖BeforeCut.unitaryProduct A n * T - T * BeforeCut.unitaryProduct A n‖ ≤
      ∑ j ∈ Finset.range (n + 1),
        ‖LinearMap.toContinuousLinearMap (BeforeCut.total (A j)) * T -
          T * LinearMap.toContinuousLinearMap (BeforeCut.total (A j))‖ := by
  have : CompleteSpace (Vec d L) := FiniteDimensional.complete ℂ (Vec d L)
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    exact norm_exp_commutator_le (star_toCLM_total_eq_neg (hskew 0 le_rfl))
  | succ k ih =>
    rw [Finset.sum_range_succ]
    unfold BeforeCut.unitaryProduct
    let S := LinearMap.toContinuousLinearMap (BeforeCut.total (A (k + 1)))
    let E := NormedSpace.exp S
    let U_k := BeforeCut.unitaryProduct A k
    have hS : star S = -S := star_toCLM_total_eq_neg (hskew (k + 1) le_rfl)
    have hk : ∀ j ≤ k, ∀ S', LinearMap.adjoint (A j S') = -(A j S') :=
      fun j hj => hskew j (Nat.le_succ_of_le hj)
    have htel : (E * U_k) * T - T * (E * U_k) =
        E * (U_k * T - T * U_k) + (E * T - T * E) * U_k := by
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    have hE : ‖E‖ ≤ 1 := norm_exp_le_one hS
    have hUk : ‖U_k‖ ≤ 1 := norm_unitaryProduct_le_one hk
    calc ‖(E * U_k) * T - T * (E * U_k)‖
        = ‖E * (U_k * T - T * U_k) + (E * T - T * E) * U_k‖ := by rw [htel]
      _ ≤ ‖E * (U_k * T - T * U_k)‖ + ‖(E * T - T * E) * U_k‖ := norm_add_le _ _
      _ ≤ ‖E‖ * ‖U_k * T - T * U_k‖ + ‖E * T - T * E‖ * ‖U_k‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ‖U_k * T - T * U_k‖ + ‖E * T - T * E‖ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hUk (norm_nonneg _))
      _ = ‖U_k * T - T * U_k‖ + ‖E * T - T * E‖ := by rw [one_mul, mul_one]
      _ ≤ (∑ j ∈ Finset.range (k + 1),
            ‖LinearMap.toContinuousLinearMap (BeforeCut.total (A j)) * T -
              T * LinearMap.toContinuousLinearMap (BeforeCut.total (A j))‖) +
            ‖S * T - T * S‖ :=
          add_le_add (ih hk) (norm_exp_commutator_le hS)

private lemma sum_two_thirds_pow_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((2 : ℝ) / 3) ^ j) ≤ 3 := by
  have heq : ∀ m : ℕ, (∑ j ∈ Finset.range m, ((2 : ℝ) / 3) ^ j) =
      3 * (1 - ((2 : ℝ) / 3) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq (n + 1)]
  have hpos : 0 ≤ ((2 : ℝ) / 3) ^ (n + 1) := by positivity
  linarith

/-- Uniform operator-norm bound `‖[Y, siteNumber x]‖ ≤ (12 * C) / U` under `BeforeCut.Generators`. -/
theorem BeforeCut.Generators.norm_commutator_siteNumber_le
    {c C : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} (hY : BeforeCut.Generators Y U c C n) (x : V d L) :
    ‖Y.toContinuousLinearEquiv.toContinuousLinearMap *
        LinearMap.toContinuousLinearMap (siteNumber x) -
      LinearMap.toContinuousLinearMap (siteNumber x) *
        Y.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ (12 * C) / U := by
  obtain ⟨A, κ, _, hYeq, hgen⟩ := hY
  rw [hYeq]
  have hskew : ∀ j ≤ n, ∀ S, LinearMap.adjoint (A j S) = -(A j S) :=
    fun j hj => (hgen j hj).2.2.1
  refine (norm_unitaryProduct_commutator_le hskew
    (LinearMap.toContinuousLinearMap (siteNumber x))).trans ?_
  have hper : ∀ j ∈ Finset.range (n + 1),
      ‖LinearMap.toContinuousLinearMap (BeforeCut.total (A j)) *
          LinearMap.toContinuousLinearMap (siteNumber x) -
        LinearMap.toContinuousLinearMap (siteNumber x) *
          LinearMap.toContinuousLinearMap (BeforeCut.total (A j))‖ ≤
        4 * (C / U * ((2 : ℝ) / 3) ^ j) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hloc, _, _, hκ, hw⟩ := hgen j hjn
    have hlog : 0 < Real.log ((j : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hκ0 : 0 ≤ κ j := (div_pos hc hlog).le.trans hκ
    have heq_onorm :
        ‖LinearMap.toContinuousLinearMap (BeforeCut.total (A j)) *
            LinearMap.toContinuousLinearMap (siteNumber x) -
          LinearMap.toContinuousLinearMap (siteNumber x) *
            LinearMap.toContinuousLinearMap (BeforeCut.total (A j))‖ =
          onorm (d := d)
            (BeforeCut.total (A j) * siteNumber x - siteNumber x * BeforeCut.total (A j)) := by
      unfold onorm
      rw [map_sub, toCLM_mul, toCLM_mul]
    rw [heq_onorm]
    exact (onorm_total_commutator_siteNumber_le hκ0 hloc x).trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hsum := Finset.sum_le_sum hper
  refine hsum.trans ?_
  have hfactor : (∑ j ∈ Finset.range (n + 1), 4 * (C / U * ((2 : ℝ) / 3) ^ j)) =
      (4 * (C / U)) * ∑ j ∈ Finset.range (n + 1), ((2 : ℝ) / 3) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfactor]
  have hw0 : 0 ≤ C / U := by
    have h0 : 0 ≤ BeforeCut.weight (κ 0) (A 0) := by
      have : (0 : ℝ) ≤ ∑ S : SetOfSites d L,
          if (0 : V d L) ∈ S then Real.exp (κ 0 * S.card) * onorm (d := d) (A 0 S) else 0 :=
        Finset.sum_nonneg fun S _ => by
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (onorm_nonneg _)
          · exact le_rfl
      exact this.trans (Finset.le_sup'
        (fun z : V d L => ∑ S : SetOfSites d L,
          if z ∈ S then Real.exp (κ 0 * S.card) * onorm (d := d) (A 0 S) else 0)
        (Finset.mem_univ (0 : V d L)))
    have hw0' := (hgen 0 (Nat.zero_le n)).2.2.2.2
    simpa only [pow_zero, mul_one] using h0.trans hw0'
  calc (4 * (C / U)) * (∑ j ∈ Finset.range (n + 1), ((2 : ℝ) / 3) ^ j)
      ≤ (4 * (C / U)) * 3 :=
        mul_le_mul_of_nonneg_left (sum_two_thirds_pow_le n) (mul_nonneg (by norm_num) hw0)
    _ = (12 * C) / U := by ring

/-- Explicit single-site charge commutator bound for `Y` under `BeforeCut.Generators`. -/
theorem BeforeCut.Generators.siteNumber_comm_le
    {c C : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} (hY : BeforeCut.Generators Y U c C n)
    (x : V d L) (y : Vec d L) :
    ‖Y (siteNumber x y) - siteNumber x (Y y)‖ ≤ (12 * C) / U * ‖y‖ := by
  let Yc := Y.toContinuousLinearEquiv.toContinuousLinearMap
  let Tc := LinearMap.toContinuousLinearMap (siteNumber x)
  have happly : Y (siteNumber x y) - siteNumber x (Y y) = (Yc * Tc - Tc * Yc) y := rfl
  rw [happly]
  exact ((Yc * Tc - Tc * Yc).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hY.norm_commutator_siteNumber_le hc x) (norm_nonneg y))

/-- Explicit single-site charge commutator bound for `Y.symm` under `BeforeCut.Generators`. -/
theorem BeforeCut.Generators.siteNumber_symm_comm_le
    {c C : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} (hY : BeforeCut.Generators Y U c C n)
    (x : V d L) (y : Vec d L) :
    ‖Y.symm (siteNumber x y) - siteNumber x (Y.symm y)‖ ≤ (12 * C) / U * ‖y‖ := by
  let z := Y.symm y
  have hy : y = Y z := (Y.apply_symm_apply y).symm
  have hiso : ‖Y.symm (siteNumber x y) - siteNumber x z‖ =
      ‖Y (siteNumber x z) - siteNumber x (Y z)‖ := by
    rw [← Y.norm_map (Y.symm (siteNumber x y) - siteNumber x z),
      map_sub, Y.apply_symm_apply, hy, norm_sub_rev]
  change ‖Y.symm (siteNumber x y) - siteNumber x z‖ ≤ (12 * C) / U * ‖y‖
  rw [hiso]
  simpa only [z, Y.symm.norm_map y] using hY.siteNumber_comm_le hc x z

/-- `BeforeCut.Generators B.Y U c C n` directly implies `SiteMotion B U (12 * C)`. -/
theorem BeforeCut.Generators.siteMotion
    {c C : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {B : Rotation d L} (hY : BeforeCut.Generators B.Y U c C n) :
    SiteMotion B U (12 * C) :=
  fun x y => hY.siteNumber_symm_comm_le hc x y

/-- Cube centered-charge commutator bound for `Y.symm` under `BeforeCut.Generators`. -/
theorem BeforeCut.Generators.cube_bound
    {c C : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} (hY : BeforeCut.Generators Y U c C n)
    (q : ℕ) (hq : q ≤ L) (z : V d L) (u : ℝ) (y : Vec d L) :
    ‖Y.symm (diagOp (centered (d := d) q z u) y) -
      diagOp (centered (d := d) q z u) (Y.symm y)‖ ≤
      (12 * C) / U * (q : ℝ) ^ d.toNat * ‖y‖ :=
  (BeforeCut.Generators.siteMotion (B := ⟨Y, 0⟩) hc hY).cube_bound q hq z u y

/-- `BeforeCut.Dressed` directly implies the single-site charge bound for `Y.symm`. -/
theorem BeforeCut.Dressed.siteNumber_symm_comm_le
    {c C κ : ℝ} (hc : 0 < c) {U : ℝ} {n : ℕ}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} {A B : BeforeCut.Family d L}
    (hD : BeforeCut.Dressed Y A B U c C κ n)
    (x : V d L) (y : Vec d L) :
    ‖Y.symm (siteNumber x y) - siteNumber x (Y.symm y)‖ ≤ (12 * C) / U * ‖y‖ :=
  hD.generators.siteNumber_symm_comm_le hc x y

end UnitaryProductBounds

/-- Uniform single-site charge bound for the full rotation before truncation:
for any `c, C > 0`, there exists `C' > 0` (explicitly `C' = 12 * C`) such that for all
`d`, `L` `[NeZero L]`, `U > 0`, `n`, and `Y` satisfying `BeforeCut.Generators Y U c C n`,
every site `x : V d L` and vector `y : Vec d L` obey
`‖Y.symm (siteNumber x y) - siteNumber x (Y.symm y)‖ ≤ C' / U * ‖y‖`. -/
theorem generator_site_motion {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (d : Dim) (L : ℕ) [NeZero L] (U : ℝ), 0 < U →
      ∀ (n : ℕ) (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L),
        BeforeCut.Generators Y U c C n →
        ∀ (x : V d L) (y : Vec d L),
          ‖Y.symm (siteNumber x y) - siteNumber x (Y.symm y)‖ ≤ C' / U * ‖y‖ :=
  ⟨12 * C, by positivity, fun _ _ _ _ _ _ _ hY x y => hY.siteNumber_symm_comm_le hc x y⟩

end FixedU
