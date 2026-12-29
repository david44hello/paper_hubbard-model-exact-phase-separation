-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpectralInverse
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

lemma sum_localDoublonProj_range (S : SetOfSites d L) :
    (∑ i ∈ Finset.range (S.card + 1), localDoublonProj S i) = 1 := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [end_sum_apply, Module.End.one_apply]
  set k := (S ∩ doublons (d := d) X).card
  have hk : k ∈ Finset.range (S.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
  rw [Finset.sum_eq_single k]
  · rw [localDoublonProj_apply, ite_eq_left rfl]
  · intro i _ hik
    rw [localDoublonProj_apply, ite_eq_right hik.symm]
  · exact fun h => absurd hk h

private lemma localDoublons_mul_proj (S : SetOfSites d L) (k : ℕ) :
    localDoublons S * localDoublonProj S k = (k : ℂ) • localDoublonProj S k := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [Module.End.mul_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    localDoublons_apply, localDoublonProj_apply]
  split_ifs with h
  · rw [h]
  · simp

private lemma proj_mul_localDoublons (S : SetOfSites d L) (k : ℕ) :
    localDoublonProj S k * localDoublons S = (k : ℂ) • localDoublonProj S k := by
  have hcomm := ((commute_localDoublons_iff S (localDoublons S)).mp (Commute.refl _) k).eq
  rw [← hcomm, localDoublons_mul_proj]

lemma inverseD_zero (S : SetOfSites d L) : inverseD S (0 : Op d L) = 0 := by
  simp [inverseD]

lemma inverseD_add (S : SetOfSites d L) (A B : Op d L) :
    inverseD S (A + B) = inverseD S A + inverseD S B := by
  unfold inverseD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, add_mul, smul_add]

lemma inverseD_neg (S : SetOfSites d L) (A : Op d L) :
    inverseD S (-A) = -inverseD S A := by
  unfold inverseD
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg, neg_mul, smul_neg]

lemma inverseD_sub (S : SetOfSites d L) (A B : Op d L) :
    inverseD S (A - B) = inverseD S A - inverseD S B := by
  rw [sub_eq_add_neg, inverseD_add, inverseD_neg, ← sub_eq_add_neg]

lemma inverseD_smul (S : SetOfSites d L) (c : ℂ) (A : Op d L) :
    inverseD S (c • A) = c • inverseD S A := by
  unfold inverseD
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]

theorem localDoublonProj_mul_inverseD_mul (S : SetOfSites d L) (i j : ℕ) (A : Op d L) :
    localDoublonProj S i * inverseD S A * localDoublonProj S j =
      ((i : ℂ) - (j : ℂ))⁻¹ • (localDoublonProj S i * A * localDoublonProj S j) := by
  by_cases hi : i < S.card + 1
  · by_cases hj : j < S.card + 1
    · have him : i ∈ Finset.range (S.card + 1) := Finset.mem_range.mpr hi
      have hjm : j ∈ Finset.range (S.card + 1) := Finset.mem_range.mpr hj
      unfold inverseD
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            ← mul_assoc (localDoublonProj S i), ← mul_assoc (localDoublonProj S i),
            localDoublonProj_mul, ite_eq_left rfl,
            mul_assoc (localDoublonProj S i * A), localDoublonProj_mul, ite_eq_left rfl]
        · intro b _ hbj
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            mul_assoc, mul_assoc, localDoublonProj_mul, ite_eq_right hbj,
            mul_zero, mul_zero, smul_zero]
        · exact fun h => absurd hjm h
      · intro a _ hai
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          ← mul_assoc (localDoublonProj S i), ← mul_assoc (localDoublonProj S i),
          localDoublonProj_mul, ite_eq_right (Ne.symm hai),
          zero_mul, zero_mul, zero_mul, smul_zero]
      · exact fun h => absurd him h
    · have hgt : S.card < j := by omega
      simp [localDoublonProj_eq_zero_of_gt hgt]
  · have hgt : S.card < i := by omega
    simp [localDoublonProj_eq_zero_of_gt hgt]

/-- (a) Exact inverse identity for the local doublon commutator `[localDoublons S, ·]`
modulo the diagonal pinch `pinchDoublons S`. -/
theorem localDoublons_comm_inverseD (S : SetOfSites d L) (A : Op d L) :
    localDoublons S * inverseD S A - inverseD S A * localDoublons S =
      A - pinchDoublons S A := by
  have hL : localDoublons S * inverseD S A =
      ∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
        ((i : ℂ) * ((i : ℂ) - (j : ℂ))⁻¹) •
          (localDoublonProj S i * A * localDoublonProj S j) := by
    unfold inverseD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc,
      localDoublons_mul_proj, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, smul_smul, mul_comm]
  have hR : inverseD S A * localDoublons S =
      ∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
        ((j : ℂ) * ((i : ℂ) - (j : ℂ))⁻¹) •
          (localDoublonProj S i * A * localDoublonProj S j) := by
    unfold inverseD
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_mul_assoc, mul_assoc (localDoublonProj S i * A),
      proj_mul_localDoublons, Algebra.mul_smul_comm, smul_smul, mul_comm]
  have hdiff : localDoublons S * inverseD S A - inverseD S A * localDoublons S =
      (∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
        localDoublonProj S i * A * localDoublonProj S j) -
      (∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
        if i = j then localDoublonProj S i * A * localDoublonProj S j else 0) := by
    rw [hL, hR, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, ← sub_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (i : ℂ) - (j : ℂ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
      rw [mul_inv_cancel₀ hne, one_smul, ite_eq_right hij, sub_zero]
  have hfull : (∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
      localDoublonProj S i * A * localDoublonProj S j) = A := by
    calc (∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
          localDoublonProj S i * A * localDoublonProj S j)
        = (∑ i ∈ Finset.range (S.card + 1), localDoublonProj S i * A) *
            (∑ j ∈ Finset.range (S.card + 1), localDoublonProj S j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i ∈ Finset.range (S.card + 1), localDoublonProj S i) * A *
            (∑ j ∈ Finset.range (S.card + 1), localDoublonProj S j) := by
          congr 1
          exact (Finset.sum_mul _ _ _).symm
      _ = A := by
          rw [sum_localDoublonProj_range S, one_mul, mul_one]
  have hdiag : (∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
      if i = j then localDoublonProj S i * A * localDoublonProj S j else 0) =
      pinchDoublons S A := by
    unfold pinchDoublons
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro j _ hji
      rw [ite_eq_right hji.symm]
    · exact fun h => absurd hi h
  rw [hdiff, hfull, hdiag]

theorem inverseD_comm_localDoublons (S : SetOfSites d L) (A : Op d L) :
    inverseD S A * localDoublons S - localDoublons S * inverseD S A =
      pinchDoublons S A - A := by
  rw [← neg_sub (localDoublons S * inverseD S A), localDoublons_comm_inverseD, neg_sub]

/-- Adjoint of `inverseD S A` for a general operator `A`. -/
theorem adjoint_inverseD_eq (S : SetOfSites d L) (A : Op d L) :
    LinearMap.adjoint (inverseD S A) = -inverseD S (LinearMap.adjoint A) := by
  rw [← LinearMap.star_eq_adjoint, ← LinearMap.star_eq_adjoint]
  have hP : ∀ k, star (localDoublonProj S k) = localDoublonProj S k := fun k => by
    rw [LinearMap.star_eq_adjoint]
    exact adjoint_eq_of_isSymmetric (localDoublonProj_isSymmetric S k)
  unfold inverseD
  rw [star_sum]
  have h1 : (∑ i ∈ Finset.range (S.card + 1),
      star (∑ j ∈ Finset.range (S.card + 1),
        ((i : ℂ) - (j : ℂ))⁻¹ • (localDoublonProj S i * A * localDoublonProj S j))) =
      ∑ i ∈ Finset.range (S.card + 1), ∑ j ∈ Finset.range (S.card + 1),
        ((i : ℂ) - (j : ℂ))⁻¹ • (localDoublonProj S j * star A * localDoublonProj S i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_smul, star_inv₀, star_sub, star_natCast, star_natCast,
      star_mul, star_mul, hP i, hP j, ← mul_assoc]
  rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hneg : ((j : ℂ) - (i : ℂ))⁻¹ = -(((i : ℂ) - (j : ℂ))⁻¹) := by
    rw [← neg_sub (i : ℂ) (j : ℂ), inv_neg]
  rw [hneg, neg_smul]

/-- (b) Skew-symmetry of `inverseD S A` whenever `A` is symmetric. -/
theorem adjoint_inverseD (S : SetOfSites d L) {A : Op d L} (hA : A.IsSymmetric) :
    LinearMap.adjoint (inverseD S A) = -inverseD S A := by
  rw [adjoint_inverseD_eq, adjoint_eq_of_isSymmetric hA]

/-- (c1) `inverseD S` preserves CAR commutation outside `S`. -/
theorem outsideCommute_inverseD {S : SetOfSites d L} {A : Op d L}
    (hA : OutsideCommute S A) :
    OutsideCommute S (inverseD S A) := by
  unfold inverseD
  refine outsideCommute_sum _ _ S fun i _ =>
    outsideCommute_sum _ _ S fun j _ => ?_
  exact (((outsideCommute_localDoublonProj S i).mul hA).mul
    (outsideCommute_localDoublonProj S j)).smul _

/-- (c2) `inverseD S` preserves local electron-number conservation on `S`. -/
theorem commute_localElectrons_inverseD {S : SetOfSites d L} {A : Op d L}
    (hA : Commute A (localElectrons S)) :
    Commute (inverseD S A) (localElectrons S) := by
  unfold inverseD
  refine Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_left _ _ _ fun j _ => ?_
  exact (((commute_localElectrons_localDoublonProj S i).mul_left hA).mul_left
    (commute_localElectrons_localDoublonProj S j)).smul_left _

/-- Family-level locality preservation under `inverseD`. -/
theorem local_inverseD {F : Family d L} (hF : Local F) :
    Local (fun S => inverseD S (F S)) := by
  intro S
  refine ⟨fun hne => (hF S).1 fun h0 => hne (by simp [h0, inverseD_zero]),
    outsideCommute_inverseD (hF S).2.1,
    commute_localElectrons_inverseD (hF S).2.2⟩

lemma transport_localDoublonProj (t : V d L) (u : Occupation d L → ℝ)
    (S : SetOfSites d L) (k : ℕ) :
    Spin.Transports (Spin.shiftO (d := d) t) u
      (localDoublonProj S k) (localDoublonProj (Spin.shiftS (d := d) t S) k) := by
  intro ψ
  ext X
  rw [localDoublonProj_apply, Spin.pull_apply, Spin.pull_apply, localDoublonProj_apply]
  have himg : Spin.shiftS (d := d) t S ∩
      doublons (d := d) (X.map (Spin.shiftO (d := d) t).toEmbedding) =
      (S ∩ doublons (d := d) X).map (Equiv.addLeft t).toEmbedding := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hyD⟩ := Finset.mem_inter.mp hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyS
      have h0 : (t + x, (0 : Fin 2)) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding ∧
          (t + x, (1 : Fin 2)) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding := by
        simpa [doublons] using hyD
      have hx0 : (x, (0 : Fin 2)) ∈ X := by simpa [Spin.shiftO] using h0.1
      have hx1 : (x, (1 : Fin 2)) ∈ X := by simpa [Spin.shiftO] using h0.2
      exact Finset.mem_map.mpr
        ⟨x, Finset.mem_inter.mpr ⟨hxS, by simp [doublons, hx0, hx1]⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hxS, hxD⟩ := Finset.mem_inter.mp hx
      have hx01 : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X := by
        simpa [doublons] using hxD
      refine Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hxS, ?_⟩
      have h0 : (t + x, (0 : Fin 2)) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding :=
        Finset.mem_map_of_mem (Spin.shiftO (d := d) t).toEmbedding hx01.1
      have h1 : (t + x, (1 : Fin 2)) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding :=
        Finset.mem_map_of_mem (Spin.shiftO (d := d) t).toEmbedding hx01.2
      simpa [doublons] using And.intro h0 h1
  rw [himg, Finset.card_map]
  split_ifs <;> simp

theorem transport_inverseD {t : V d L} {u : Occupation d L → ℝ}
    {S : SetOfSites d L} {A A' : Op d L}
    (hA : Spin.Transports (Spin.shiftO (d := d) t) u A A') :
    Spin.Transports (Spin.shiftO (d := d) t) u
      (inverseD S A) (inverseD (Spin.shiftS (d := d) t S) A') := by
  unfold inverseD
  have hcard : (Spin.shiftS (d := d) t S).card = S.card := Finset.card_map _
  rw [hcard]
  refine Spin.Transports.sumOn _ _ _ fun i =>
    Spin.Transports.sumOn _ _ _ fun j => ?_
  exact (((transport_localDoublonProj t u S i).mul hA).mul
    (transport_localDoublonProj t u S j)).smul _

/-- Family-level translation covariance preservation under `inverseD`. -/
theorem covariant_inverseD {F : Family d L} (hF : Covariant F) :
    Covariant (fun S => inverseD S (F S)) :=
  fun _ _ hg S => transport_inverseD (hF _ _ hg S)

/-- Global doublon commutator `[D, inverseD S A] = A - pinchDoublons S A` for `A` local to `S`. -/
theorem D_comm_inverseD {S : SetOfSites d L} {A : Op d L} (hA : OutsideCommute S A) :
    D d L * inverseD S A - inverseD S A * D d L = A - pinchDoublons S A := by
  have hD : D d L = localDoublons S + ∑ x ∈ Sᶜ, doubleOp x := by
    unfold D localDoublons
    exact (Finset.sum_add_sum_compl S doubleOp).symm
  have hout : Commute (∑ x ∈ Sᶜ, doubleOp x) (inverseD S A) :=
    Commute.sum_left _ _ _ fun x hx =>
      ((outsideCommute_inverseD hA).doubleOp (Finset.mem_compl.mp hx)).symm
  rw [hD, add_mul, mul_add, hout.eq]
  have hcancel : (localDoublons S * inverseD S A + inverseD S A * ∑ x ∈ Sᶜ, doubleOp x) -
      (inverseD S A * localDoublons S + inverseD S A * ∑ x ∈ Sᶜ, doubleOp x) =
      localDoublons S * inverseD S A - inverseD S A * localDoublons S := by
    abel
  rw [hcancel, localDoublons_comm_inverseD]

/-- (d) `inverseD S A` is purely off-diagonal with respect to `localDoublons S`. -/
theorem pinchDoublons_inverseD (S : SetOfSites d L) (A : Op d L) :
    pinchDoublons S (inverseD S A) = 0 := by
  unfold pinchDoublons
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [localDoublonProj_mul_inverseD_mul, sub_self, inv_zero, zero_smul]

/-- `inverseD S` vanishes on any diagonal operator `pinchDoublons S A`. -/
theorem inverseD_pinchDoublons (S : SetOfSites d L) (A : Op d L) :
    inverseD S (pinchDoublons S A) = 0 := by
  unfold inverseD
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [sub_self, inv_zero, zero_smul]
  · unfold pinchDoublons
    rw [Finset.mul_sum, Finset.sum_mul]
    suffices hz : (∑ k ∈ Finset.range (S.card + 1),
        localDoublonProj S i *
          (localDoublonProj S k * A * localDoublonProj S k) *
          localDoublonProj S j) = 0 by
      rw [hz, smul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      rw [mul_assoc, mul_assoc, localDoublonProj_mul, ite_eq_right hij,
        mul_zero, mul_zero]
    · rw [← mul_assoc (localDoublonProj S i), ← mul_assoc (localDoublonProj S i),
        localDoublonProj_mul, ite_eq_right hik, zero_mul, zero_mul, zero_mul]

end BeforeCut

end FixedU
