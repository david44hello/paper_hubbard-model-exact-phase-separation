-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import WeakExchange.Absorb
public import HubbardCoexistence.Phys.Bridge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace

variable {d : Dim} {L : ℕ} [NeZero L]

lemma sites_card (d : Dim) (L : ℕ) [NeZero L] :
    (Finset.univ : SetOfSites d L).card = torusSites d L := by
  simp [V,Site,torusSites]

theorem charge_sector {n : ℕ} {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) :
    chargeOp (d := d) Finset.univ ψ = (((torusSites d L:ℝ) - n:ℝ):ℂ) • ψ := by
  ext X
  rw [chargeOp,localVacancies_eq,add_sub_cancel_right,sites_card,LinearMap.sub_apply,
    LinearMap.smul_apply,Module.End.one_apply,PiLp.sub_apply,PiLp.smul_apply,
    PiLp.smul_apply,localElectrons_apply]
  by_cases he : X.card = n
  · simp [he,sub_mul]
  · simp [hψ X he]

lemma endpoint_sum (hL : 3 ≤ L) (A : V d L → Op d L) :
    (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y then A x else 0) =
      (2 * (d.toReal:ℂ)) • ∑ x, A x := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,torus_degree _ _ hL,← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  cases d <;> norm_num [Dim.toReal,Dim.toNat]

lemma other_sum (hL : 3 ≤ L) (A : V d L → Op d L) :
    (∑ x, ∑ y, if (torusGraph d.toNat L).Adj x y then A y else 0) =
      (2 * (d.toReal:ℂ)) • ∑ x, A x := by
  rw [Finset.sum_comm,← endpoint_sum hL]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  exact if_congr (SimpleGraph.adj_comm _ _ _) rfl rfl

lemma region_total (Z : Interaction d) (U : ℝ) (hL : 3 ≤ L) :
    regionOp Z U (Finset.univ : SetOfSites d L) =
      Z.ham U L + ((2*d.toReal:ℝ):ℂ) • chargeOp (d := d) Finset.univ := by
  have hb (x y : V d L) :
      (if (torusGraph d.toNat L).Adj x y then bondEnergy (d := d) U x y else 0) =
      (if (torusGraph d.toNat L).Adj x y then
        bondHopD (d := d) x y - (exchangeJ U:ℂ) • singletOp x y else 0) +
      (if (torusGraph d.toNat L).Adj x y then emptyOp x else 0) +
      (if (torusGraph d.toNat L).Adj x y then emptyOp y else 0) := by
    split
    · unfold bondEnergy; abel
    · simp
  have hp : (Finset.univ : SetOfSites d L).powerset = Finset.univ := by ext; simp
  rw [regionOp,hp,Interaction.ham,chargeOp]
  simp only [hb,Finset.sum_add_distrib]
  rw [endpoint_sum hL (fun x : V d L => emptyOp x),other_sum hL (fun x : V d L => emptyOp x)]
  unfold localVacancies localDoublons FixedU.BeforeCut.total D
  push_cast
  module

theorem grand_sector (Z : Interaction d) {U : ℝ} (hu : 0 < U)
    (a₀ m : ℝ) (hL : 3 ≤ L) {n : ℕ} {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) (hn : ‖ψ‖ = 1) :
    grand Z U a₀ m Finset.univ 0 ψ =
      polaronR d U ^ 2 * (expect (Z.ham U L) ψ + a₀ * exchangeJ U * torusSites d L +
        2*d.toReal*((torusSites d L:ℝ)-n)) - m * ((torusSites d L:ℝ)-n) := by
  have hv := Absorb.polaronR_sq_mul_exchange d
    (show 0 < exchangeJ U by unfold exchangeJ; positivity)
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hv
  rw [grand,region_total Z U hL,regionVol,sites_card,hn]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,one_pow,mul_one]
  unfold expect
  rw [LinearMap.add_apply,LinearMap.smul_apply,charge_sector hψ,inner_add_right,
    inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  simp [div_eq_mul_inv,← hv]
  ring

end ExactHubbard
