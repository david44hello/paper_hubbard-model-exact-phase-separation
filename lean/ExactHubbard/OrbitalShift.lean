-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TailControl
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L n : ℕ} [NeZero L]

abbrev Mode (d : Dim) (L : ℕ) := V d L × Fin 2

lemma mode_count (d : Dim) (L : ℕ) [NeZero L] :
    Fintype.card (Mode d L) = 2 * torusSites d L := by
  simp [Mode,V,Site,torusSites,mul_comm]

lemma remove_count {ψ : Vec d L} (hn : ψ ∈ electronSector (Mode d L) n) :
    (∑ p : Mode d L, LinearMap.adjoint (annihilate p) * annihilate p) ψ =
      ((n:ℝ):ℂ) • ψ := by
  ext X
  change (∑ p : Mode d L, create p * annihilate p) ψ X = _
  rw [end_sum_apply,PiLp.smul_apply,smul_eq_mul]
  simp_rw [create_annihilate_self_apply]
  rw [← Finset.sum_filter,Finset.sum_const]
  by_cases hx : X.card = n
  · simp [hx,nsmul_eq_mul]
  · simp [hn X hx]

lemma anti (p : Mode d L) :
    annihilate p * create p = 1 - create p * annihilate p := by
  ext ψ X
  rw [Module.End.mul_apply,annihilate_apply,LinearMap.sub_apply,PiLp.sub_apply,
      Module.End.one_apply,create_annihilate_self_apply]
  by_cases hx : p ∈ X
  · simp [hx]
  · rw [ite_eq_right hx,create_apply,ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert hx,← mul_assoc,← Complex.ofReal_mul,jwSign_mul_self]
    simp [hx]

lemma add_count {ψ : Vec d L} (hn : ψ ∈ electronSector (Mode d L) n) :
    (∑ p : Mode d L, LinearMap.adjoint (create p) * create p) ψ =
      ((((2*torusSites d L:ℕ):ℝ) - n : ℝ):ℂ) • ψ := by
  have he (p : Mode d L) : LinearMap.adjoint (create p) = annihilate p := by
    rw [create,LinearMap.adjoint_adjoint]
  simp_rw [he,anti]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,mode_count,
    LinearMap.sub_apply,← Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply,Module.End.one_apply,
    show (∑ p : Mode d L, create p * annihilate p) ψ = _ from remove_count hn]
  rw [← sub_smul]
  simp

lemma remove_mem {ψ : Vec d L} (hn : ψ ∈ electronSector (Mode d L) (n+1)) (p : Mode d L) :
    annihilate p ψ ∈ electronSector (Mode d L) n := by
  intro X hX
  rw [annihilate_apply]
  split
  · rfl
  · rename_i h
    rw [hn _ (by rw [Finset.card_insert_of_notMem h]; omega),mul_zero]

lemma add_mem {ψ : Vec d L} (hn : ψ ∈ electronSector (Mode d L) n) (p : Mode d L) :
    create p ψ ∈ electronSector (Mode d L) (n+1) := by
  intro X hX
  rw [create_apply]
  split
  · rename_i h
    have := Finset.card_pos.mpr ⟨p,h⟩
    rw [hn _ (by rw [Finset.card_erase_of_mem h]; omega),mul_zero]
  · rfl

lemma row_inner {T : Mode d L → Op d L} {ψ : Vec d L} {k : ℝ}
    (hp : (∑ p, LinearMap.adjoint (T p) * T p) ψ = (k:ℂ) • ψ) (φ : Vec d L) :
    ∑ p, (⟪T p ψ, T p φ⟫_ℂ).re = k * (⟪ψ, φ⟫_ℂ).re := by
  have h := congrArg (fun v => (⟪v,φ⟫_ℂ).re) hp
  simpa only [LinearMap.sum_apply,Module.End.mul_apply,sum_inner,LinearMap.adjoint_inner_left,
    Complex.re_sum,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] using h

lemma row_sq {T : Mode d L → Op d L} {ψ : Vec d L} {k : ℝ}
    (hp : (∑ p, LinearMap.adjoint (T p) * T p) ψ = (k:ℂ) • ψ) (hn : ‖ψ‖ = 1) :
    ∑ p, ‖T p ψ‖^2 = k := by
  simpa [inner_self_eq_norm_sq_to_K,hn,← Complex.ofReal_pow] using row_inner hp ψ

lemma row_norm {T : Mode d L → Op d L} {ψ : Vec d L} {k : ℝ}
    (hp : (∑ p, LinearMap.adjoint (T p) * T p) ψ = (k:ℂ) • ψ) (hn : ‖ψ‖ = 1) :
    ∑ p, ‖T p ψ‖ ≤ Real.sqrt (2 * torusSites d L) * Real.sqrt k := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Mode d L))
      (fun _ => (1:ℝ)) (fun p => ‖T p ψ‖)
  rw [row_sq hp hn] at h
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,mode_count,
    nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le h

end ExactHubbard.Full
