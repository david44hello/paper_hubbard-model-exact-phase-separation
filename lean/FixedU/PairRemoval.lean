-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RemovalOps
public import FixedU.RemovalLocal
public import FixedU.RemovalPhysical
public import FixedU.Comparison
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Two-step removal-and-filling component at sites `(x, y)` for sector `h` and `j + 1` doublons:
first remove a spin-down electron at doubly occupied `x`, weighted by `(j + 1)^{-1/2}`, then fill
empty site `y` with spin up, weighted by `(h + j + 1)^{-1/2}`. -/
def pairComponent (h j : ℕ) (p : V d L × V d L) (ψ : Vec d L) : Vec d L :=
  fillComponent (h + j) p.2 (removeComponent j p.1 ψ)

theorem pairComponent_eq (h j : ℕ) (x y : V d L) (ψ : Vec d L) :
    pairComponent h j (x, y) ψ =
      ((((Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ *
         (Real.sqrt ((h + j + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        fillUp y (removeDown x ψ)) := by
  unfold pairComponent fillComponent removeComponent
  rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_comm]

theorem removeComponent_sectorH {h j : ℕ} (hh : h + 1 ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (x : V d L) :
    removeComponent j x ψ ∈ sectorH d L (h + 1) :=
  Submodule.smul_mem _ _ (removeDown_sectorH hh hp x)

theorem removeComponent_charge {j : ℕ} {ψ : Vec d L}
    (hc : Charge (d := d) (j + 1) ψ) (x : V d L) :
    Charge (d := d) j (removeComponent j x ψ) := by
  intro X hX
  rw [removeComponent, PiLp.smul_apply, smul_eq_mul, removeDown_charge hc x X hX, mul_zero]

theorem removeComponent_vacancy {h j : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (hc : Charge (d := d) (j + 1) ψ) (x : V d L) :
    Vacancy (d := d) ((h + j) + 1) (removeComponent j x ψ) := by
  have hv0 : Vacancy (d := d) ((h + j) + 1) ψ := by
    simpa only [Nat.add_assoc] using vacancy_of_sector_charge hh hp hc
  intro X hX
  rw [removeComponent, PiLp.smul_apply, smul_eq_mul, removeDown_vacancy hv0 x X hX, mul_zero]

theorem pairComponent_mem_sectorH {h j : ℕ} {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (p : V d L × V d L) :
    pairComponent h j p ψ ∈ sectorH d L h := by
  rcases p with ⟨x, y⟩
  rw [pairComponent_eq]
  exact Submodule.smul_mem _ _ (fillUp_removeDown_sectorH hp x y)

theorem pairComponent_charge {h j : ℕ} {ψ : Vec d L}
    (hc : Charge (d := d) (j + 1) ψ) (p : V d L × V d L) :
    Charge (d := d) j (pairComponent h j p ψ) := by
  rcases p with ⟨x, y⟩
  rw [pairComponent_eq]
  intro X hX
  rw [PiLp.smul_apply, smul_eq_mul, fillUp_charge (removeDown_charge hc x) y X hX, mul_zero]

theorem sum_norm_sq_pairComponent {h j : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (hc : Charge (d := d) (j + 1) ψ) :
    (∑ p : V d L × V d L, ‖pairComponent h j p ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  dsimp only [pairComponent]
  have hinner : ∀ x : V d L,
      (∑ y : V d L, ‖fillComponent (h + j) y (removeComponent j x ψ)‖ ^ 2) =
        ‖removeComponent j x ψ‖ ^ 2 :=
    fun x => sum_norm_sq_fillComponent (removeComponent_vacancy hh hp hc x)
  simp_rw [hinner]
  exact sum_norm_sq_removeComponent hc

/-- Combined two-step energy bound by summation over `S` from minimal projector hypotheses. -/
theorem sum_expect_pairComponent_le (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (M : ℝ) (hW : W_tot = ∑ S : SetOfSites d L, W S)
    (hout : ∀ S, OutsideCommute S (W S))
    (hd : ∀ S, Commute (W S) (localDoublonProj (d := d) S 0))
    (hv : ∀ S, Commute (W S) (localVacancyProj (d := d) S 0))
    (hmom : ∀ y : V d L,
      (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ M)
    {h j : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (hc : Charge (d := d) (j + 1) ψ) :
    (∑ p : V d L × V d L, expect W_tot (pairComponent h j p ψ)) ≤
      expect W_tot ψ + 4 * M * ‖ψ‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  dsimp only [pairComponent]
  have hfill : ∀ x : V d L,
      (∑ y : V d L, expect W_tot (fillComponent (h + j) y (removeComponent j x ψ))) ≤
        expect W_tot (removeComponent j x ψ) + 2 * M * ‖removeComponent j x ψ‖ ^ 2 :=
    fun x => sum_expect_fillComponent_le W_tot W M hW hout hv hmom
      (removeComponent_vacancy hh hp hc x)
  have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun x _ => hfill x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_sq_removeComponent hc] at hsum1
  have hrem := sum_expect_removeComponent_le W_tot W M hW hout hd hmom hc
  linarith only [hsum1, hrem]

/-- Minimal projector-based local decomposition of an operator `W_tot` on Fock space. -/
structure ProjectorDecomposition (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (C : ℝ) : Prop where
  total_eq : W_tot = ∑ S : SetOfSites d L, W S
  symm : ∀ S, (W S).IsSymmetric
  outside : ∀ S, OutsideCommute S (W S)
  doublon_zero : ∀ S, Commute (W S) (localDoublonProj (d := d) S 0)
  vacancy_zero : ∀ S, Commute (W S) (localVacancyProj (d := d) S 0)
  moment : ∀ y : V d L,
    (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ C / 2

/-- Local decomposition of `W_tot = ∑_S W_S` as stated in Section 2 of the paper:
each `W_S` is symmetric, commutes with `c` and `c†` outside `S`, commutes with local electron
and doublon counts inside `S`, and satisfies `sup_y ∑_{S ∋ y} |S| ‖W_S‖ ≤ C / 2`. -/
structure LocalDecomposition (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (C : ℝ) : Prop where
  total_eq : W_tot = ∑ S : SetOfSites d L, W S
  symm : ∀ S, (W S).IsSymmetric
  outside : ∀ S, OutsideCommute S (W S)
  electrons : ∀ S, Commute (W S) (localElectrons S)
  doublons : ∀ S, Commute (W S) (localDoublons S)
  moment : ∀ y : V d L,
    (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ C / 2

/-- Equivalent formulation expressing local conservation by commutation with all projectors onto
local double-occupancy counts and local vacancy counts inside `S`. -/
structure AllProjectorDecomposition (W_tot : Op d L) (W : SetOfSites d L → Op d L)
    (C : ℝ) : Prop where
  total_eq : W_tot = ∑ S : SetOfSites d L, W S
  symm : ∀ S, (W S).IsSymmetric
  outside : ∀ S, OutsideCommute S (W S)
  doublon_proj : ∀ S k, Commute (W S) (localDoublonProj (d := d) S k)
  vacancy_proj : ∀ S k, Commute (W S) (localVacancyProj (d := d) S k)
  moment : ∀ y : V d L,
    (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W S) else 0) ≤ C / 2

theorem LocalDecomposition.toAllProjectorDecomposition
    {W_tot : Op d L} {W : SetOfSites d L → Op d L} {C : ℝ}
    (h : LocalDecomposition W_tot W C) :
    AllProjectorDecomposition W_tot W C where
  total_eq := h.total_eq
  symm := h.symm
  outside := h.outside
  doublon_proj S k := (commute_localDoublons_iff S (W S)).mp (h.doublons S) k
  vacancy_proj S k := (commute_localVacancies_iff S (W S)).mp
    (commute_localVacancies (h.electrons S) (h.doublons S)) k
  moment := h.moment

theorem AllProjectorDecomposition.toProjectorDecomposition
    {W_tot : Op d L} {W : SetOfSites d L → Op d L} {C : ℝ}
    (h : AllProjectorDecomposition W_tot W C) :
    ProjectorDecomposition W_tot W C where
  total_eq := h.total_eq
  symm := h.symm
  outside := h.outside
  doublon_zero S := h.doublon_proj S 0
  vacancy_zero S := h.vacancy_proj S 0
  moment := h.moment

theorem LocalDecomposition.toProjectorDecomposition
    {W_tot : Op d L} {W : SetOfSites d L → Op d L} {C : ℝ}
    (h : LocalDecomposition W_tot W C) :
    ProjectorDecomposition W_tot W C :=
  h.toAllProjectorDecomposition.toProjectorDecomposition

theorem AllProjectorDecomposition.commute_D
    {W_tot : Op d L} {W : SetOfSites d L → Op d L} {C : ℝ}
    (h : AllProjectorDecomposition W_tot W C) :
    Commute (D d L) W_tot := by
  rw [h.total_eq]
  refine Commute.sum_right _ _ _ fun S _ => ?_
  exact commute_D_of_local (h.outside S)
    ((commute_localDoublons_iff S (W S)).mpr (h.doublon_proj S))

theorem LocalDecomposition.commute_D
    {W_tot : Op d L} {W : SetOfSites d L → Op d L} {C : ℝ}
    (h : LocalDecomposition W_tot W C) :
    Commute (D d L) W_tot :=
  h.toAllProjectorDecomposition.commute_D

theorem LocalDecomposition.add {W₁_tot W₂_tot : Op d L}
    {W₁ W₂ : SetOfSites d L → Op d L} {C₁ C₂ : ℝ}
    (h₁ : LocalDecomposition W₁_tot W₁ C₁) (h₂ : LocalDecomposition W₂_tot W₂ C₂) :
    LocalDecomposition (W₁_tot + W₂_tot) (fun S => W₁ S + W₂ S) (C₁ + C₂) where
  total_eq := by rw [h₁.total_eq, h₂.total_eq, Finset.sum_add_distrib]
  symm S := (h₁.symm S).add (h₂.symm S)
  outside S := (h₁.outside S).add (h₂.outside S)
  electrons S := (h₁.electrons S).add_left (h₂.electrons S)
  doublons S := (h₁.doublons S).add_left (h₂.doublons S)
  moment y := by
    have hle : (∑ S : SetOfSites d L,
        if y ∈ S then (S.card : ℝ) * onorm (d := d) (W₁ S + W₂ S) else 0) ≤
        (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W₁ S) else 0) +
        (∑ S : SetOfSites d L, if y ∈ S then (S.card : ℝ) * onorm (d := d) (W₂ S) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hy : y ∈ S
      · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold onorm
        rw [map_add]
        exact norm_add_le _ _
      · simp [hy]
    linarith [hle, h₁.moment y, h₂.moment y]

namespace Rotation

/-- Main pair-removal theorem under minimal zero-doublon and zero-vacancy projector commutation. -/
theorem removal_of_projectors (B : Rotation d L) {W : SetOfSites d L → Op d L} {C : ℝ}
    (hW : ProjectorDecomposition B.W W C) :
    B.Removal C := by
  intro h hh j ψ hp hc
  let e := (Fintype.equivFin (V d L × V d L)).symm
  refine ⟨Fintype.card (V d L × V d L), fun i => pairComponent h j (e i) ψ, ?_, ?_, ?_⟩
  · intro i
    exact ⟨pairComponent_mem_sectorH hp (e i), pairComponent_charge hc (e i)⟩
  · rw [Equiv.sum_comp e fun p => ‖pairComponent h j p ψ‖ ^ 2]
    exact sum_norm_sq_pairComponent hh hp hc
  · rw [Equiv.sum_comp e fun p => expect B.W (pairComponent h j p ψ)]
    have hb := sum_expect_pairComponent_le B.W W (C / 2) hW.total_eq hW.outside
      hW.doublon_zero hW.vacancy_zero hW.moment hh hp hc
    linarith only [hb]

/-- Main pair-removal theorem under commutation with all local doublon and vacancy projectors. -/
theorem removal_of_all_projectors (B : Rotation d L) {W : SetOfSites d L → Op d L} {C : ℝ}
    (hW : AllProjectorDecomposition B.W W C) :
    B.Removal C :=
  B.removal_of_projectors hW.toProjectorDecomposition

/-- Main pair-removal theorem from the local support, conservation, and norm-moment assumptions
on `B.W = ∑_S W_S` in Lemma 2.2. -/
theorem removal_of_local (B : Rotation d L) {W : SetOfSites d L → Op d L} {C : ℝ}
    (hW : LocalDecomposition B.W W C) :
    B.Removal C :=
  B.removal_of_projectors hW.toProjectorDecomposition

/-- Full Lemma 2.2 conclusions on `B.K U` and `rawH d L U h` directly from `LocalDecomposition`
(which supplies both `Commute (D d L) B.W` and `B.Removal C`). -/
theorem sector_conclusions_of_local (B : Rotation d L) {W : SetOfSites d L → Op d L}
    {U C : ℝ} {Z : Perturbation d}
    (hp : 0 < U) (hU : 4 * C ≤ U)
    (hy : B.Preserves) (hr : B.Residual U) (he : B.Projected U Z)
    (hW : LocalDecomposition B.W W C) {h : ℕ} (hh : h ≤ torusSites d L) :
    groundEnergy (B.K U) (sectorH d L h) = Z.F (exchangeJ U) L h ∧
    (∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
      Z.F (exchangeJ U) L h + U / 2 * expect (D d L) ψ ≤ expect (B.K U) ψ) ∧
    |rawH d L U h - Z.F (exchangeJ U) L h| ≤ torusSites d L * remainder U :=
  sector_conclusions hp hU hy hr he hW.commute_D (B.removal_of_local hW) hh

end Rotation

/-- Applicability check 1: any family of symmetric, doublon-pinched local CAR recipe terms
`dressedRecipeTerm P S` with first support moment at most `C / 2` satisfies `LocalDecomposition`,
hence `B.Removal C` and `Commute (D d L) B.W`. -/
theorem localDecomposition_dressedRecipe (P : Recipe d) (C : ℝ)
    (hmom : ∀ y : V d L,
      (∑ S : SetOfSites d L,
        if y ∈ S then (S.card : ℝ) * onorm (d := d) (dressedRecipeTerm P S) else 0) ≤ C / 2) :
    LocalDecomposition (∑ S : SetOfSites d L, dressedRecipeTerm P S)
      (dressedRecipeTerm P) C where
  total_eq := rfl
  symm := dressedRecipeTerm_isSymmetric P
  outside := outsideCommute_dressedRecipeTerm P
  electrons := commute_localElectrons_dressedRecipeTerm P
  doublons := commute_localDoublons_dressedRecipeTerm P
  moment := hmom

/-- Nearest-neighbor `D`-conserving hopping decomposition `V_0` on the periodic torus graph. -/
def vZeroTerm (S : SetOfSites d L) : Op d L :=
  (((1 / 2 : ℝ) : ℂ)) • ∑ x ∈ S, ∑ y ∈ S,
    if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
      bondHopD x y
    else 0

lemma vZeroTerm_eq_univ_sum (S : SetOfSites d L) :
    vZeroTerm S = (((1 / 2 : ℝ) : ℂ)) • ∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        bondHopD x y
      else 0 := by
  unfold vZeroTerm
  congr 1
  have h1 : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        bondHopD x y else 0) =
      ∑ x ∈ S, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
          bondHopD x y else 0 := by
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_subset (Finset.subset_univ S) fun y _ hyS => ?_
    refine ite_eq_right fun h => hyS ?_
    rw [← h.2]; simp
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hxS ?_
  rw [← h.2]; simp

theorem localDecomposition_vZero (C : ℝ)
    (hmom : ∀ y : V d L,
      (∑ S : SetOfSites d L,
        if y ∈ S then (S.card : ℝ) * onorm (d := d) (vZeroTerm S) else 0) ≤ C / 2) :
    LocalDecomposition (∑ S : SetOfSites d L, vZeroTerm S) vZeroTerm C where
  total_eq := rfl
  symm S := by
    unfold vZeroTerm
    refine LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) (LinearMap.isSymmetric_sum S fun x _ =>
      LinearMap.isSymmetric_sum S fun y _ => ?_)
    split_ifs
    · exact bondHopD_isSymmetric x y
    · exact LinearMap.IsSymmetric.zero
  outside S := by
    unfold vZeroTerm
    refine (outsideCommute_sum S _ S fun x _ =>
      outsideCommute_sum S _ S fun y _ => ?_).smul _
    split_ifs with h
    · rw [← h.2]
      exact outsideCommute_bondHopD x y
    · exact OutsideCommute.zero S
  electrons S := by
    unfold vZeroTerm
    refine (Commute.sum_left _ _ _ fun x _ =>
      Commute.sum_left _ _ _ fun y _ => ?_).smul_left _
    split_ifs with h
    · rw [← h.2]
      exact commute_localElectrons_bondHopD x y
    · exact Commute.zero_left _
  doublons S := by
    unfold vZeroTerm
    refine (Commute.sum_left _ _ _ fun x _ =>
      Commute.sum_left _ _ _ fun y _ => ?_).smul_left _
    split_ifs with h
    · rw [← h.2]
      exact commute_localDoublons_bondHopD x y
    · exact Commute.zero_left _
  moment := hmom

/-- Explicit uniform first-moment bound for `vZeroTerm` across all torus sizes `L`. -/
theorem vZero_moment_bound (y₀ : V d L) :
    (∑ S : SetOfSites d L,
      if y₀ ∈ S then (S.card : ℝ) * onorm (d := d) (vZeroTerm S) else 0) ≤
      16 * (d.toNat : ℝ) := by
  have hS_term : ∀ S : SetOfSites d L,
      (if y₀ ∈ S then (S.card : ℝ) * onorm (d := d) (vZeroTerm S) else 0) ≤
      ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S ∧ y₀ ∈ S then
          (4 : ℝ)
        else 0 := by
    intro S
    by_cases hy₀ : y₀ ∈ S
    · rw [ite_eq_left hy₀, vZeroTerm_eq_univ_sum]
      have hnorm : onorm (d := d) ((((1 / 2 : ℝ) : ℂ)) • ∑ x : V d L, ∑ y : V d L,
          if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
            bondHopD x y else 0) ≤
          (1 / 2 : ℝ) * ∑ x : V d L, ∑ y : V d L,
            if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
              (4 : ℝ) else 0 := by
        have hsm : onorm (d := d) ((((1 / 2 : ℝ) : ℂ)) • ∑ x : V d L, ∑ y : V d L,
            if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
              bondHopD x y else 0) =
            (1 / 2 : ℝ) * onorm (d := d) (∑ x : V d L, ∑ y : V d L,
              if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
                bondHopD x y else 0) := by
          unfold onorm
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        rw [hsm]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hs1 : onorm (d := d) (∑ x : V d L, ∑ y : V d L,
            if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
              bondHopD x y else 0) ≤
            ∑ x : V d L, onorm (d := d) (∑ y : V d L,
              if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
                bondHopD x y else 0) := by
          unfold onorm; rw [map_sum]; exact norm_sum_le _ _
        refine hs1.trans (Finset.sum_le_sum fun x _ => ?_)
        have hs2 : onorm (d := d) (∑ y : V d L,
            if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
              bondHopD x y else 0) ≤
            ∑ y : V d L, onorm (d := d)
              (if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
                bondHopD x y else 0) := by
          unfold onorm; rw [map_sum]; exact norm_sum_le _ _
        refine hs2.trans (Finset.sum_le_sum fun y _ => ?_)
        split_ifs
        · exact onorm_bondHopD_le x y
        · simp [onorm]
      refine (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h : (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hy₀⟩]
        have hc2 : S.card ≤ 2 := by
          rw [← h.2]
          exact (Finset.card_insert_le x {y}).trans (by simp)
        have hcr : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc2
        linarith
      · have h' : ¬((torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S ∧ y₀ ∈ S) :=
          fun hh => h ⟨hh.1, hh.2.1⟩
        rw [ite_eq_right h, ite_eq_right h', mul_zero]
    · rw [ite_eq_right hy₀]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun S _ => hS_term S).trans ?_
  rw [Finset.sum_comm]
  have hcollapse : (∑ x : V d L, ∑ S : SetOfSites d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S ∧ y₀ ∈ S then
        (4 : ℝ) else 0) =
      ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ y₀ ∈ ({x, y} : SetOfSites d L) then
          (4 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single ({x, y} : SetOfSites d L)]
    · by_cases h : (torusGraph d.toNat L).Adj x y ∧ y₀ ∈ ({x, y} : SetOfSites d L)
      · rw [ite_eq_left ⟨h.1, rfl, h.2⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h ⟨hh.1, hh.2.2⟩), ite_eq_right h]
    · intro S _ hS
      exact ite_eq_right fun hh => hS hh.2.1.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hcollapse]
  have hsplit : (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ y₀ ∈ ({x, y} : SetOfSites d L) then (4 : ℝ) else 0) ≤
      (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ y₀ = x then (4 : ℝ) else 0) +
      (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ y₀ = y then (4 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hadj : (torusGraph d.toNat L).Adj x y
    · by_cases hx : y₀ = x
      · have hm : y₀ ∈ ({x, y} : SetOfSites d L) := by simp [hx]
        rw [ite_eq_left ⟨hadj, hm⟩, ite_eq_left ⟨hadj, hx⟩]
        by_cases hy : y₀ = y
        · rw [ite_eq_left ⟨hadj, hy⟩]; norm_num
        · rw [ite_eq_right (fun h => hy h.2)]; norm_num
      · by_cases hy : y₀ = y
        · have hm : y₀ ∈ ({x, y} : SetOfSites d L) := by simp [hy]
          rw [ite_eq_left ⟨hadj, hm⟩, ite_eq_right (fun h => hx h.2), ite_eq_left ⟨hadj, hy⟩]
          norm_num
        · have hm : y₀ ∉ ({x, y} : SetOfSites d L) := by simp [hx, hy]
          rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => hx h.2),
            ite_eq_right (fun h => hy h.2)]
          norm_num
    · rw [ite_eq_right (fun h => hadj h.1), ite_eq_right (fun h => hadj h.1),
        ite_eq_right (fun h => hadj h.1)]
      norm_num
  have hdeg := torus_degLe_aux d.toNat L y₀
  have hdeg_r : ((Finset.univ.filter fun z : V d L =>
      (torusGraph d.toNat L).Adj y₀ z).card : ℝ) ≤ 2 * (d.toNat : ℝ) := by
    exact_mod_cast hdeg
  have hleft : (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ y₀ = x then (4 : ℝ) else 0) ≤
      8 * (d.toNat : ℝ) := by
    rw [Finset.sum_eq_single y₀]
    · have hite : ∀ y : V d L,
          (if (torusGraph d.toNat L).Adj y₀ y ∧ y₀ = y₀ then (4 : ℝ) else 0) =
          if (torusGraph d.toNat L).Adj y₀ y then (4 : ℝ) else 0 := by
        intro y
        by_cases h : (torusGraph d.toNat L).Adj y₀ y
        · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
        · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
      rw [Finset.sum_congr rfl fun y _ => hite y, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      linarith
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  have hright : (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y ∧ y₀ = y then (4 : ℝ) else 0) ≤
      8 * (d.toNat : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_eq_single y₀]
    · have hite : ∀ x : V d L,
          (if (torusGraph d.toNat L).Adj x y₀ ∧ y₀ = y₀ then (4 : ℝ) else 0) =
          if (torusGraph d.toNat L).Adj y₀ x then (4 : ℝ) else 0 := by
        intro x
        by_cases h : (torusGraph d.toNat L).Adj y₀ x
        · rw [ite_eq_left ⟨h.symm, rfl⟩, ite_eq_left h]
        · rw [ite_eq_right (fun hh => h hh.1.symm), ite_eq_right h]
      rw [Finset.sum_congr rfl fun x _ => hite x, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      linarith
    · intro y _ hy
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy h.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  linarith [hsplit, hleft, hright]

/-- Unconditional `LocalDecomposition` and `B.Removal` for the nearest-neighbor `D`-conserving
hopping operator `V_0` on full Fock space, uniform in the torus size `L`. -/
theorem localDecomposition_vZero_explicit :
    LocalDecomposition (∑ S : SetOfSites d L, vZeroTerm S) vZeroTerm (32 * (d.toNat : ℝ)) :=
  localDecomposition_vZero (32 * (d.toNat : ℝ)) fun y₀ => by
    linarith [vZero_moment_bound (d := d) (L := L) y₀]

theorem removal_vZero (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) :
    (Rotation.mk Y (∑ S : SetOfSites d L, vZeroTerm S)).Removal (32 * (d.toNat : ℝ)) :=
  Rotation.removal_of_local _ localDecomposition_vZero_explicit

/-- On the projected subspace `D = 0`, `∑_S vZeroTerm S` agrees identically with the infinite-U
(`J = 0`) projected `t-J` kinetic Hamiltonian `Π V_hop Π = tJOp G 0`. -/
theorem vZero_on_projected {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    (∑ S : SetOfSites d L, vZeroTerm S) ψ = tJOp (torusGraph d.toNat L) 0 ψ := by
  have hsum : (∑ S : SetOfSites d L, vZeroTerm S) =
      (((1 / 2 : ℝ) : ℂ)) • ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then bondHopD x y else 0 := by
    simp_rw [vZeroTerm_eq_univ_sum]
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single ({x, y} : SetOfSites d L)]
    · simp
    · intro S _ hS
      exact ite_eq_right fun h => hS h.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsum, LinearMap.smul_apply, LinearMap.sum_apply]
  have hbond : ∀ x y : V d L,
      bondHopD x y ψ =
        compress (d := d)
          (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))) ψ := by
    intro x y
    apply pinchDoublons_on_projected _ hp
    apply OutsideCommute.neg
    have hx : x ∈ ({x, y} : SetOfSites d L) := by simp
    have hy : y ∈ ({x, y} : SetOfSites d L) := by simp
    rw [Fin.sum_univ_two]
    exact ((OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx)).add
      ((OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx))
  have hinner : (∑ x : V d L, (∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y then bondHopD x y else 0) ψ) =
      compress (d := d) (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then
          (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)))
        else 0) ψ := by
    unfold compress
    simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : (torusGraph d.toNat L).Adj x y
    · rw [ite_eq_left hadj, ite_eq_left hadj]
      exact hbond x y
    · simp [hadj]
  rw [hinner]
  have hhop : (((1 / 2 : ℝ) : ℂ)) • (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y then
        (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)))
      else 0) = hoppingOp (torusGraph d.toNat L) := by
    have hsplit : (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then
          (-∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ)))
        else 0) =
        (-∑ x : V d L, ∑ y : V d L,
          if (torusGraph d.toNat L).Adj x y then
            ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) +
        (-∑ x : V d L, ∑ y : V d L,
          if (torusGraph d.toNat L).Adj x y then
            ∑ σ : Fin 2, create (y, σ) * annihilate (x, σ) else 0) := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : (torusGraph d.toNat L).Adj x y
      · simp [hadj, Finset.sum_add_distrib]
      · simp [hadj]
    have hsym : (-∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then
          ∑ σ : Fin 2, create (y, σ) * annihilate (x, σ) else 0) =
        (-∑ x : V d L, ∑ y : V d L,
          if (torusGraph d.toNat L).Adj x y then
            ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0) := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hadj : (torusGraph d.toNat L).Adj x y
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · have hadj' : ¬(torusGraph d.toNat L).Adj y x := fun h => hadj h.symm
        rw [ite_eq_right hadj, ite_eq_right hadj']
    rw [hsplit, hsym]
    unfold hoppingOp
    rw [← two_smul ℂ, smul_smul]
    have h2 : (((1 / 2 : ℝ) : ℂ)) * (2 : ℂ) = 1 := by push_cast; norm_num
    rw [h2, one_smul]
  unfold tJOp compress
  have hz : ((0 / 2 : ℝ) : ℂ) = 0 := by push_cast; norm_num
  rw [hz, zero_smul, sub_zero, ← hhop]
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul]

end FixedU
