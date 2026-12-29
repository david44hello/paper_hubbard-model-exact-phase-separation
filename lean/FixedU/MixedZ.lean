-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExchangeZ
public import FixedU.SpatialTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace

/-- A mixed state supported on the indicated subspace of the Fock space. -/
def DensityOn {ι : Type} [Fintype ι] (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K

lemma density_expansion {ι : Type} [Fintype ι] [DecidableEq ι] {K : Submodule ℂ (Fock ι)}
    {ρ : Module.End ℂ (Fock ι)} (hp : DensityOn K ρ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ψ : Fin n → Fock ι), (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧ (∀ i, ψ i ∈ K ∧ ‖ψ i‖ = 1) ∧
    ρ = ∑ i, (w i : ℂ) • pureOp (ψ i) := by
  have hz : groundEnergy 0 K = 0 := by
    by_cases h : ∃ ψ ∈ K, ‖ψ‖ = 1
    · obtain ⟨ψ,h1,h2⟩ := h
      have hmin : IsLeast {r : ℝ | ∃ φ : Fock ι, φ ∈ K ∧ ‖φ‖ = 1 ∧
          r = (⟪φ, (0 : Module.End ℂ (Fock ι)) φ⟫_ℂ).re} 0 := by
        refine ⟨⟨ψ,h1,h2,by simp⟩,?_⟩
        rintro r ⟨φ,_,_,rfl⟩
        simp
      exact hmin.csInf_eq
    · have hempty : {r : ℝ | ∃ φ : Fock ι, φ ∈ K ∧ ‖φ‖ = 1 ∧
          r = (⟪φ, (0 : Module.End ℂ (Fock ι)) φ⟫_ℂ).re} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro r ⟨φ,h1,h2,_⟩
        exact h ⟨φ,h1,h2⟩
      rw [groundEnergy,hempty,Real.sInf_empty]
  have h0 : IsGroundState 0 K ρ := ⟨hp.1,hp.2.1,hp.2.2, by simp [stateExpect,hz]⟩
  obtain ⟨n,w,ψ,hw,hs,hψ,hρ⟩ := ground_state_mixture 0 K ρ h0
  exact ⟨n,w,ψ,hw,hs,fun i => ⟨(hψ i).1,(hψ i).2.1⟩,hρ⟩

lemma mix_expect {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → ℝ)
    (ψ : Fin n → Fock ι) (A : Module.End ℂ (Fock ι)) :
    stateExpect A (∑ i, (w i : ℂ) • pureOp (ψ i)) = ∑ i, w i * expect A (ψ i) := by
  rw [stateExpect,Finset.mul_sum,map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,map_smul,trace_mul_pureOp,smul_eq_mul,Complex.re_ofReal_mul,expect]

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ}

def vacancies (ρ : Op d L) (A : SetOfSites d L) : ℝ :=
  ∑ x ∈ A, ∑ X : Occupation d L,
    if (x,0) ∉ X ∧ (x,1) ∉ X then basisProb ρ X else 0

lemma mix_vacancies {n : ℕ} (w : Fin n → ℝ) (ψ : Fin n → Vec d L) (A : SetOfSites d L) :
    vacancies (d := d) (∑ i, (w i : ℂ) • pureOp (ψ i)) A =
      ∑ i, w i * ∑ x ∈ A, vacancyMean (d := d) (ψ i) x := by
  unfold vacancies vacancyMean
  simp_rw [basis_mixture,pure_prob,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  split <;> simp

/-- Lemma 3.1 for arbitrary projected density matrices, in unscaled units. -/
theorem zbound_mixed (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (A : SetOfSites d L)
    (ρ : Op d L) (hp : DensityOn (projectedSpace (V d L)) ρ) :
    (∑ S : SetOfSites d L, if Disjoint S A then 0 else |stateExpect (Z.term S) ρ|) ≤
      shortFactor d C₀ * J * vacancies (d := d) ρ (expandTwo (d := d) A) +
      ε * J * A.card := by
  obtain ⟨n,w,ψ,hw,hs,hψ,rfl⟩ := density_expansion hp
  rw [mix_vacancies]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (zbound_unscaled hA hL ht hj hc A (ψ i)
      (hψ i).1 (hψ i).2) (hw i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hd : Disjoint S A
    · simp [hd]
    · simp only [hd,ite_false,mix_expect]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (hw i)]
  · rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def filledSubspace (A : SetOfSites d L) : Submodule ℂ (Vec d L) where
  carrier := {ψ | ψ ∈ projectedSpace (V d L) ∧ Perturbation.noVacancy (d := d) A ψ}
  zero_mem' := ⟨Submodule.zero_mem _,by intro X h; exact (h rfl).elim⟩
  add_mem' := by
    intro ψ φ hψ hφ
    refine ⟨Submodule.add_mem _ hψ.1 hφ.1,?_⟩
    intro X h
    by_cases hx : ψ X = 0
    · exact hφ.2 X (fun hy => h (by simp [hx,hy]))
    · exact hψ.2 X hx
  smul_mem' := by
    intro c ψ hψ
    exact ⟨Submodule.smul_mem _ _ hψ.1,fun X h => hψ.2 X fun hx => h (by simp [hx])⟩

namespace Spin

def internal (Z : Perturbation d) (J : ℝ) (A : SetOfSites d L) : Op d L :=
  (∑ S ∈ A.powerset, Z.term S) - ((J/2:ℝ) : ℂ) •
    ∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then singletOp x y else 0

theorem internal_expect (Z : Perturbation d) (J : ℝ) (A : SetOfSites d L) (ψ : Vec d L) :
    expect (internal Z J A) ψ = partValue A (terms Z J ψ) := by
  rw [part_formula,internal,expect,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul]
  unfold localZ exchangeOn expect
  simp only [LinearMap.sum_apply,inner_sum,Complex.re_sum]
  have he (x y : V d L) :
      (⟪ψ,(if (torusGraph d.toNat L).Adj x y then singletOp x y else 0) ψ⟫_ℂ).re =
      if (torusGraph d.toNat L).Adj x y then (⟪ψ,singletOp x y ψ⟫_ℂ).re else 0 := by split <;> simp
  simp_rw [he]
  ring

theorem exchange_finite_mixed (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hr : 1 ≤ Z.range)
    (A : SetOfSites d L) (ρ : Op d L) (hp : DensityOn (filledSubspace (d := d) A) ρ) :
    -stateExpect (internal Z J A) ρ ≤
      -Z.F J L 0 / torusSites d L * A.card +
      2 * surfaceCostZ d J ε * (edgeStrip (d := d) Z.range A).card := by
  obtain ⟨n,w,ψ,hw,hs,hψ,rfl⟩ := density_expansion hp
  rw [mix_expect]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left
      (exchange_finite hA hL ht hj hr A (hψ i).1.1 (hψ i).1.2 (hψ i).2) (hw i))
  simpa only [internal_expect,← Finset.sum_mul,hs,one_mul,mul_neg,Finset.sum_neg_distrib] using h
end Spin

end FixedU
