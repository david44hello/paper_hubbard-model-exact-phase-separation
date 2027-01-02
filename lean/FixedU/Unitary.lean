-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Product
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C : ℝ}

def allElectrons (d : Dim) (L : ℕ) [NeZero L] :=
  LinearMap.toContinuousLinearMap (localElectrons (d := d) (Finset.univ : SetOfSites d L))

lemma sector_iff_eigen (ψ : Vec d L) (n : ℕ) :
    ψ ∈ electronSector (V d L × Fin 2) n ↔ allElectrons d L ψ = (n:ℂ) • ψ := by
  have hh (X : Occupation d L) : allElectrons d L ψ X = (X.card:ℂ) * ψ X := by
    change localElectrons (d := d) Finset.univ ψ X = _
    simp [localElectrons_apply]
  constructor
  · intro hp
    ext X
    rw [hh,PiLp.smul_apply,smul_eq_mul]
    by_cases h : X.card = n
    · rw [h]
    · simp [hp X h]
  · intro he X hx
    have h := congrArg (fun χ : Vec d L => χ X) he
    change allElectrons d L ψ X = ((n:ℂ) • ψ) X at h
    rw [hh,PiLp.smul_apply,smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (fun he => hx (Nat.cast_injective (R := ℂ) he))

lemma clTotal_number {A : Family d L} (ha : SupportedFamily A) :
    Commute (clTotal A) (allElectrons d L) := by
  have h : Commute (total A) (localElectrons (d := d) Finset.univ) :=
    Commute.sum_left _ _ _ fun S _ => ((ha S).1.mono (Finset.subset_univ S)).electrons
  exact show clTotal A * allElectrons d L = allElectrons d L * clTotal A by
    rw [clTotal,allElectrons,← toCLM_mul,← toCLM_mul,h.eq]

lemma clTotal_shift {A : Family d L} (ha : Covariant A)
    (t : V d L) {u : Occupation d L → ℝ} (hu : Spin.shiftSigns (d := d) t u) :
    Commute (clTotal A) (shiftMap t u) := by
  apply ContinuousLinearMap.ext
  exact ha.total t hu

namespace Room
variable (h : Room d U C N)
include h

lemma product_commute (L : ℕ) [NeZero L] (hj : j ≤ N) (W : Vec d L →L[ℂ] Vec d L)
    (hh : ∀ A : Family d L, SupportedFamily A → Covariant A → Commute (clTotal A) W) :
    Commute (productAt d L U j) W := by
  have hfactor (i : ℕ) (hi : i ≤ N) : Commute (factor d L U i) W := by
    have hr := h.regular_input L (hi.trans (Nat.le_succ _))
    exact (hh _ (hr.support.generate U) (generator_covariant hr.trans U)).exp_left
  induction j with
  | zero => exact hfactor 0 hj
  | succ j ih => exact (hfactor (j+1) hj).mul_left (ih (by omega))

def Y (h : Room d U C N) (L : ℕ) [NeZero L] : Vec d L ≃ₗᵢ[ℂ] Vec d L :=
  Unitary.linearIsometryEquiv ⟨productAt d L U N,h.product_unitary L le_rfl⟩

lemma Y_apply (ψ : Vec d L) : h.Y L ψ = productAt d L U N ψ := rfl

theorem Y_preserves (ψ : Vec d L) (k : ℕ) :
    h.Y L ψ ∈ electronSector (V d L × Fin 2) k ↔ ψ ∈ electronSector (V d L × Fin 2) k := by
  have hcom := h.product_commute L (le_refl N) (allElectrons d L) fun _ ha _ => clTotal_number ha
  have hx : allElectrons d L (h.Y L ψ) = h.Y L (allElectrons d L ψ) :=
    DFunLike.congr_fun hcom.eq.symm ψ
  rw [sector_iff_eigen,sector_iff_eigen,hx,← map_smul,(h.Y L).injective.eq_iff]

theorem Y_shifts (t : V d L) {u : Occupation d L → ℝ}
    (hu : Spin.shiftSigns (d := d) t u) (ψ : Vec d L) :
    h.Y L (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      Spin.pull (Spin.shiftO (d := d) t) u (h.Y L ψ) :=
  DFunLike.congr_fun
    (h.product_commute L (le_refl N) (shiftMap t u) (fun _ _ ht => clTotal_shift ht t hu)).eq ψ

theorem Y_conjugate (L : ℕ) [NeZero L] :
    conjugate (h.Y L) (hubbardModelOp (torusGraph d.toNat L) U) =
      (U:ℂ) • D d L + total (diag (after d L U N)) + total (high (after d L U N)) := by
  have he : total (diag (after d L U N)) + total (high (after d L U N)) = total (after d L U N) := by
    rw [total,total,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [high,Pi.sub_apply,add_sub_cancel]
  rw [add_assoc,he]
  apply LinearMap.ext
  intro ψ
  have hx := DFunLike.congr_fun (h.product_action L (le_refl N)) ((h.Y L).symm ψ)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← h.Y_apply ((h.Y L).symm ψ),(h.Y L).apply_symm_apply] at hx
  exact hx

end Room
end BeforeCut

end FixedU
