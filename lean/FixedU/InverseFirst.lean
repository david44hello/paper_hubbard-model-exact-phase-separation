-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.InverseCalc
public import FixedU.BondRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

lemma star_rawHop (u v : V d L) : star (rawHop (d := d) u v) = rawHop (d := d) u v := by
  have hgen : ∀ a b : V d L × Fin 2,
      star (create a * annihilate b : Op d L) = create b * annihilate a := fun a b => by
    rw [star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, create,
      LinearMap.adjoint_adjoint]
    rfl
  unfold rawHop
  rw [star_neg, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [star_add, hgen, hgen, add_comm]

lemma rawHop_isSymmetric (u v : V d L) : (rawHop (d := d) u v).IsSymmetric :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (star_rawHop u v)

theorem hops_isSymmetric (S : SetOfSites d L) : (hops S).IsSymmetric := by
  unfold hops
  refine LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
    (LinearMap.isSymmetric_sum S fun x _ => LinearMap.isSymmetric_sum S fun y _ => ?_)
  split_ifs
  · exact rawHop_isSymmetric x y
  · exact LinearMap.IsSymmetric.zero

private lemma localDoublonProj_two_mul_hopGen {u v a b : V d L} (huv : u ≠ v)
    (hab : a ≠ b) (hb : b = u ∨ b = v) (σ : Fin 2) :
    localDoublonProj (d := d) {u, v} 2 * (create (a, σ) * annihilate (b, σ)) = 0 := by
  apply LinearMap.ext
  intro ψ
  ext X
  simp only [LinearMap.zero_apply, PiLp.zero_apply]
  rw [localDoublonProj_pair_two huv, Module.End.mul_apply, Module.End.mul_apply,
    double_apply (d := d)]
  by_cases hu : (u, (0 : Fin 2)) ∈ X ∧ (u, (1 : Fin 2)) ∈ X
  · rw [ite_eq_left hu, double_apply (d := d)]
    by_cases hv : (v, (0 : Fin 2)) ∈ X ∧ (v, (1 : Fin 2)) ∈ X
    · rw [ite_eq_left hv]
      have hab' : (a, σ) ≠ (b, σ) := fun h => hab (Prod.mk.inj h).1
      rw [create_annihilate_apply hab']
      have hbX : (b, σ) ∈ X := by
        rcases hb with rfl | rfl
        · fin_cases σ <;> [exact hu.1; exact hu.2]
        · fin_cases σ <;> [exact hv.1; exact hv.2]
      exact ite_eq_right fun h => h.2 hbX
    · exact ite_eq_right hv
  · exact ite_eq_right hu

lemma localDoublonProj_two_mul_rawHop {u v : V d L} (huv : u ≠ v) :
    localDoublonProj (d := d) {u, v} 2 * rawHop u v = 0 := by
  unfold rawHop
  rw [mul_neg, Finset.mul_sum]
  suffices h0 : (∑ σ : Fin 2, localDoublonProj (d := d) {u, v} 2 *
      (create (u, σ) * annihilate (v, σ) + create (v, σ) * annihilate (u, σ))) = 0 by
    rw [h0, neg_zero]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [mul_add,
    localDoublonProj_two_mul_hopGen huv huv (Or.inr rfl) σ,
    localDoublonProj_two_mul_hopGen huv huv.symm (Or.inl rfl) σ,
    add_zero]

lemma rawHop_mul_localDoublonProj_two {u v : V d L} (huv : u ≠ v) :
    rawHop u v * localDoublonProj (d := d) {u, v} 2 = 0 := by
  have h := congrArg star (localDoublonProj_two_mul_rawHop (d := d) huv)
  have hP : star (localDoublonProj (d := d) {u, v} 2) =
      localDoublonProj (d := d) {u, v} 2 := by
    rw [LinearMap.star_eq_adjoint]
    exact adjoint_eq_of_isSymmetric (localDoublonProj_isSymmetric _ 2)
  simpa only [star_mul, star_zero, star_rawHop, hP] using h

lemma minus_pair {u v : V d L} (hadj : (torusGraph d.toNat L).Adj u v) :
    minus (d := d) {u, v} =
      localDoublonProj (d := d) {u, v} 0 * rawHop u v * localDoublonProj (d := d) {u, v} 1 +
      localDoublonProj (d := d) {u, v} 1 * rawHop u v * localDoublonProj (d := d) {u, v} 2 := by
  have hP : ∀ k, star (localDoublonProj (d := d) {u, v} k) =
      localDoublonProj (d := d) {u, v} k := fun k => by
    rw [LinearMap.star_eq_adjoint]
    exact adjoint_eq_of_isSymmetric (localDoublonProj_isSymmetric _ k)
  unfold minus
  rw [← LinearMap.star_eq_adjoint, plus_pair hadj, star_add,
    star_mul, star_mul, star_mul, star_mul,
    hP 0, hP 1, hP 2, star_rawHop, ← mul_assoc, ← mul_assoc]

lemma inverseD_hops_pair {u v : V d L} (hadj : (torusGraph d.toNat L).Adj u v) :
    inverseD (d := d) {u, v} (hops (d := d) {u, v}) =
      plus (d := d) {u, v} - minus (d := d) {u, v} := by
  have huv : u ≠ v := hadj.ne
  have h20 : localDoublonProj (d := d) {u, v} 2 * rawHop u v *
      localDoublonProj (d := d) {u, v} 0 = 0 := by
    rw [localDoublonProj_two_mul_rawHop huv, zero_mul]
  have h02 : localDoublonProj (d := d) {u, v} 0 * rawHop u v *
      localDoublonProj (d := d) {u, v} 2 = 0 := by
    rw [mul_assoc, rawHop_mul_localDoublonProj_two huv, mul_zero]
  unfold inverseD
  rw [Finset.card_pair huv, hops_pair hadj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h20, h02, smul_zero, smul_zero]
  have c00 : (((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ))⁻¹ = 0 := by norm_num
  have c01 : (((0 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))⁻¹ = -1 := by norm_num
  have c10 : (((1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ))⁻¹ = 1 := by norm_num
  have c11 : (((1 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))⁻¹ = 0 := by norm_num
  have c12 : (((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ))⁻¹ = -1 := by norm_num
  have c21 : (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))⁻¹ = 1 := by norm_num
  have c22 : (((2 : ℕ) : ℂ) - ((2 : ℕ) : ℂ))⁻¹ = 0 := by norm_num
  rw [c00, c01, c10, c11, c12, c21, c22,
    zero_smul, zero_smul, zero_smul, one_smul, one_smul, neg_one_smul, neg_one_smul,
    plus_pair hadj, minus_pair hadj]
  abel

private lemma hops_eq_zero_of_not_adj_pair {S : SetOfSites d L}
    (h : ¬∃ u v : V d L, (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S) :
    hops S = 0 := by
  unfold hops
  suffices h0 : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        -∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))
      else 0) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  exact ite_eq_right fun huv => h ⟨u, v, huv⟩

private lemma vZeroTerm_eq_zero_of_not_adj_pair {S : SetOfSites d L}
    (h : ¬∃ u v : V d L, (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S) :
    vZeroTerm S = 0 := by
  unfold vZeroTerm
  suffices h0 : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        bondHopD x y else 0) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  exact ite_eq_right fun huv => h ⟨u, v, huv⟩

/-- Exact identity `inverseD S (hops S) = plus S - minus S` on every support `S`,
showing that `inverseD` produces the required first-step generator `first`. -/
theorem inverseD_hops (S : SetOfSites d L) :
    inverseD S (hops S) = plus S - minus S := by
  by_cases hbond : ∃ u v : V d L,
      (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S
  · obtain ⟨u, v, hadj, rfl⟩ := hbond
    exact inverseD_hops_pair hadj
  · have hh : hops S = 0 := hops_eq_zero_of_not_adj_pair hbond
    have hp : plus S = 0 := by simp [plus, hh]
    have hm : minus S = 0 := by simp [minus, hp]
    rw [hh, inverseD_zero, hp, hm, sub_zero]

/-- The diagonal doublon pinch of `hops S` is identically `vZeroTerm S` for all `S`. -/
theorem pinchDoublons_hops (S : SetOfSites d L) :
    pinchDoublons S (hops S) = vZeroTerm S := by
  by_cases hbond : ∃ u v : V d L,
      (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S
  · obtain ⟨u, v, hadj, rfl⟩ := hbond
    rw [vZeroTerm_pair hadj, hops_pair hadj]
    unfold pinchDoublons
    rw [Finset.card_pair hadj.ne, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  · have hh : hops S = 0 := hops_eq_zero_of_not_adj_pair hbond
    have hv : vZeroTerm S = 0 := vZeroTerm_eq_zero_of_not_adj_pair hbond
    simp [pinchDoublons, hh, hv]

/-- Applying `inverseD S` to the off-diagonal hopping `hops S - vZeroTerm S` gives `plus S - minus S`. -/
theorem inverseD_hops_sub_vZeroTerm (S : SetOfSites d L) :
    inverseD S (hops S - vZeroTerm S) = plus S - minus S := by
  rw [inverseD_sub, ← pinchDoublons_hops, inverseD_pinchDoublons, sub_zero, inverseD_hops]

/-- Componentwise expression of `first d L U` in terms of `inverseD` and `hops`. -/
theorem first_apply_eq_inverseD (U : ℝ) (S : SetOfSites d L) :
    first d L U S = ((U⁻¹ : ℝ) : ℂ) • inverseD S (hops S) := by
  rw [inverseD_hops]
  rfl

/-- Family-level expression `first d L U = fun S => U⁻¹ • inverseD S (hops S)`. -/
theorem first_eq_smul_inverseD_hops (U : ℝ) :
    first d L U = fun S => ((U⁻¹ : ℝ) : ℂ) • inverseD S (hops S) := by
  funext S
  exact first_apply_eq_inverseD U S

theorem first_apply_eq_inverseD_smul (U : ℝ) (S : SetOfSites d L) :
    first d L U S = inverseD S (((U⁻¹ : ℝ) : ℂ) • hops S) := by
  rw [inverseD_smul, first_apply_eq_inverseD]

theorem outsideCommute_hops (S : SetOfSites d L) : OutsideCommute S (hops S) := by
  unfold hops
  refine (outsideCommute_sum S _ S fun x hx =>
    outsideCommute_sum S _ S fun y hy => ?_).smul _
  split_ifs
  · apply OutsideCommute.neg
    exact outsideCommute_sum Finset.univ _ S fun σ _ =>
      (OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx)
  · exact OutsideCommute.zero S

theorem commute_localElectrons_hops (S : SetOfSites d L) :
    Commute (hops S) (localElectrons S) := by
  unfold hops
  refine (Commute.sum_left _ _ _ fun x hx =>
    Commute.sum_left _ _ _ fun y hy => ?_).smul_left _
  split_ifs
  · refine (Commute.sum_left _ _ _ fun σ _ => ?_).neg_left
    exact (commute_localElectrons_bilinear hx hy).add_left
      (commute_localElectrons_bilinear hy hx)
  · exact Commute.zero_left _

theorem local_hops : Local (hops : Family d L) := by
  intro S
  refine ⟨?_, outsideCommute_hops S, commute_localElectrons_hops S⟩
  intro hne
  have hbond : ∃ u v : V d L,
      (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S := by
    by_contra h
    exact hne (hops_eq_zero_of_not_adj_pair h)
  obtain ⟨u, v, hadj, rfl⟩ := hbond
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u, by simp⟩, ?_⟩
  intro ⟨z, hz⟩
  rcases (by simpa using hz : z = u ∨ z = v) with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hadj

theorem localDoublons_comm_plus_sub_minus (S : SetOfSites d L) :
    localDoublons S * (plus S - minus S) - (plus S - minus S) * localDoublons S =
      hops S - vZeroTerm S := by
  rw [← inverseD_hops, localDoublons_comm_inverseD, pinchDoublons_hops]

theorem D_comm_plus_sub_minus (S : SetOfSites d L) :
    D d L * (plus S - minus S) - (plus S - minus S) * D d L =
      hops S - vZeroTerm S := by
  rw [← inverseD_hops, D_comm_inverseD (outsideCommute_hops S), pinchDoublons_hops]

theorem adjoint_plus_sub_minus (S : SetOfSites d L) :
    LinearMap.adjoint (plus S - minus S) = -(plus S - minus S) := by
  rw [← inverseD_hops]
  exact adjoint_inverseD S (hops_isSymmetric S)

theorem adjoint_first (U : ℝ) (S : SetOfSites d L) :
    LinearMap.adjoint (first d L U S) = -(first d L U S) := by
  rw [first_apply_eq_inverseD, ← LinearMap.star_eq_adjoint, star_smul,
    RCLike.star_def, Complex.conj_ofReal, LinearMap.star_eq_adjoint,
    adjoint_inverseD S (hops_isSymmetric S), smul_neg]

theorem pinchDoublons_plus_sub_minus (S : SetOfSites d L) :
    pinchDoublons S (plus S - minus S) = 0 := by
  rw [← inverseD_hops, pinchDoublons_inverseD]

theorem pinchDoublons_first (U : ℝ) (S : SetOfSites d L) :
    pinchDoublons S (first d L U S) = 0 := by
  rw [first_apply_eq_inverseD_smul, pinchDoublons_inverseD]

theorem local_first (U : ℝ) : Local (first d L U) := by
  intro S
  have hinv := local_inverseD (local_hops (d := d) (L := L)) S
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    apply hinv.1
    intro h0
    dsimp only at h0
    apply hne
    rw [first_apply_eq_inverseD, h0, smul_zero]
  · rw [first_apply_eq_inverseD]
    exact hinv.2.1.smul _
  · rw [first_apply_eq_inverseD]
    exact hinv.2.2.smul_left _

private lemma hops_eq_univ_sum (S : SetOfSites d L) :
    hops S = (((1 / 2 : ℝ) : ℂ)) • ∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        rawHop x y
      else 0 := by
  unfold hops
  congr 1
  change (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        rawHop x y else 0) = _
  have h1 : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        rawHop x y else 0) =
      ∑ x ∈ S, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
          rawHop x y else 0 := by
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_subset (Finset.subset_univ S) fun y _ hyS => ?_
    refine ite_eq_right fun h => hyS ?_
    rw [← h.2]; simp
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hxS ?_
  rw [← h.2]; simp

private lemma transport_rawHop {t : V d L} {u : Occupation d L → ℝ}
    (hg : Spin.shiftSigns (d := d) t u) (x y : V d L) :
    Spin.Transports (Spin.shiftO (d := d) t) u
      (rawHop x y) (rawHop (t + x) (t + y)) := by
  have hneg : ∀ A B : Op d L,
      Spin.Transports (Spin.shiftO (d := d) t) u A B →
      Spin.Transports (Spin.shiftO (d := d) t) u (-A) (-B) := fun _ _ h => by
    simpa only [neg_one_smul] using h.smul (-1 : ℂ)
  unfold rawHop
  apply hneg
  apply Spin.Transports.sumOn
  intro σ
  exact (Spin.transport_bilinear hg (x, σ) (y, σ)).add
    (Spin.transport_bilinear hg (y, σ) (x, σ))

theorem covariant_hops : Covariant (hops : Family d L) := by
  intro t u hg S
  rw [hops_eq_univ_sum S, hops_eq_univ_sum (Spin.shiftS (d := d) t S)]
  apply Spin.Transports.smul
  let g : V d L → Op d L := fun x => ∑ y : V d L,
    if (torusGraph d.toNat L).Adj x y ∧
        ({x, y} : SetOfSites d L) = Spin.shiftS (d := d) t S then
      rawHop x y else 0
  have heq1 : (∑ x : V d L, g x) = ∑ x : V d L, g (t + x) :=
    (Equiv.sum_comp (Equiv.addLeft t) g).symm
  change Spin.Transports (Spin.shiftO (d := d) t) u _ (∑ x : V d L, g x)
  rw [heq1]
  apply Spin.Transports.sumOn
  intro x
  let g₂ : V d L → Op d L := fun y =>
    if (torusGraph d.toNat L).Adj (t + x) y ∧
        ({t + x, y} : SetOfSites d L) = Spin.shiftS (d := d) t S then
      rawHop (t + x) y else 0
  have heq2 : (∑ y : V d L, g₂ y) = ∑ y : V d L, g₂ (t + y) :=
    (Equiv.sum_comp (Equiv.addLeft t) g₂).symm
  change Spin.Transports (Spin.shiftO (d := d) t) u _ (∑ y : V d L, g₂ y)
  rw [heq2]
  apply Spin.Transports.sumOn
  intro y
  dsimp only [g₂]
  have hadj : (torusGraph d.toNat L).Adj (t + x) (t + y) ↔
      (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph, add_assoc]
  have hpairs : ({t + x, t + y} : SetOfSites d L) = Spin.shiftS (d := d) t {x, y} := by
    change _ = Finset.map _ _
    simp
  simp only [hadj, hpairs, Equiv.apply_eq_iff_eq]
  split_ifs
  · exact transport_rawHop hg x y
  · exact Spin.Transports.zero _ _

theorem covariant_first (U : ℝ) : Covariant (first d L U) := by
  intro t u hg S
  rw [first_apply_eq_inverseD, first_apply_eq_inverseD]
  exact (transport_inverseD (covariant_hops t u hg S)).smul _

section FirstRecipe

def pFirst {d : Dim} (U : ℝ) (i : Fin d.toNat) : PolynomialOn d (bondSites i) :=
  pSmul ((U⁻¹ : ℝ) : ℂ) (pSub (pPlus i) (pMinus i))

def firstShape {d : Dim} (U : ℝ) (i : Fin d.toNat) : Shape d :=
  ⟨bondSites i, pFirst U i⟩

def firstRecipe2 (d : Dim) (U : ℝ) : Recipe d :=
  (List.finRange d.toNat).map (firstShape U)

def firstSeries (d : Dim) (U : ℝ) : Series d
  | 2 => firstRecipe2 d U
  | _ => []

theorem firstSeries_shapes (d : Dim) (U : ℝ) : Shapes (firstSeries d U) := by
  intro n sh hsh
  match n with
  | 0 => simp [firstSeries] at hsh
  | 1 => simp [firstSeries] at hsh
  | 2 =>
    simp only [firstSeries, firstRecipe2, List.mem_map] at hsh
    obtain ⟨i, _, rfl⟩ := hsh
    exact bondSites_card_and_connected i
  | n + 3 => simp [firstSeries] at hsh

lemma realize_pFirst (hL : 1 < L) (U : ℝ) (i : Fin d.toNat) (x : V d L) :
    realize (d := d) x (pFirst U i) = first d L U (torusBond i x) := by
  rw [pFirst, realize_pSmul, realize_pSub, realize_pPlus hL, realize_pMinus hL]
  rfl

lemma first_eq_zero_of_card_ne_two (U : ℝ) {S : SetOfSites d L} (hS : S.card ≠ 2) :
    first d L U S = 0 := by
  have hnot : ¬∃ u v : V d L,
      (torusGraph d.toNat L).Adj u v ∧ ({u, v} : SetOfSites d L) = S := by
    rintro ⟨u, v, hadj, rfl⟩
    exact hS (Finset.card_pair hadj.ne)
  rw [first_apply_eq_inverseD, hops_eq_zero_of_not_adj_pair hnot, inverseD_zero, smul_zero]

lemma first_eq_localTerm (hL : 2 < L) (U : ℝ) (S : SetOfSites d L) :
    first d L U S = localTerm (firstRecipe2 d U) S := by
  have hL1 : 1 < L := by omega
  have hlt : localTerm (firstRecipe2 d U) S =
      ∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pFirst U i) else 0 := by
    unfold localTerm firstRecipe2
    rw [List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    simp [firstShape, image_place_bondSites]
  rw [hlt]
  by_cases hex : ∃ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x = S
  · obtain ⟨i₀, x₀, hix₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hix₀, realize_pFirst hL1, hix₀]
      · intro x _ hx
        exact ite_eq_right fun h => hx (torusBond_inj hL (h.trans hix₀.symm)).2
      · exact fun h => absurd (Finset.mem_univ x₀) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hi ?_
      exact (torusBond_inj hL (h.trans hix₀.symm)).1
    · exact fun h => absurd (Finset.mem_univ i₀) h
  · have hex' : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S :=
      fun i x h => hex ⟨i, x, h⟩
    have hrhs : (∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pFirst U i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ite_eq_right (hex' i x)
    rw [hrhs, first_apply_eq_inverseD, hops_eq_zero_of_not_torusBond hex',
      inverseD_zero, smul_zero]

theorem firstSeries_agrees (hL : 2 < L) (U : ℝ) :
    Agrees (firstSeries d U) (first d L U) := by
  intro S _
  by_cases h2 : S.card = 2
  · rw [h2]
    exact first_eq_localTerm hL U S
  · have hempty : firstSeries d U S.card = [] := by
      rcases (show S.card = 0 ∨ S.card = 1 ∨ 3 ≤ S.card by omega) with h0 | h1 | h3
      · simp [h0, firstSeries]
      · simp [h1, firstSeries]
      · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 3 := ⟨S.card - 3, by omega⟩
        simp [hk, firstSeries]
    rw [hempty, first_eq_zero_of_card_ne_two U h2]
    simp [localTerm]

theorem first_recipe (d : Dim) (U : ℝ) :
    ∃ Q : Series d, Shapes Q ∧
      ∀ L : ℕ, ∀ [NeZero L], 2 < L → Agrees Q (first d L U) :=
  ⟨firstSeries d U, firstSeries_shapes d U, fun _ _ hL => firstSeries_agrees hL U⟩

end FirstRecipe

end BeforeCut

end FixedU
