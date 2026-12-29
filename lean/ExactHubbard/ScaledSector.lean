-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CompareSector
public import FixedU.CriticalZ
public import FixedU.ChargeScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L h : ℕ} [NeZero L] {U C₀ ε a₀ : ℝ} {Z : Interaction d} {e : ℝ → ℝ}

def scaled (Z : Interaction d) (U a₀ : ℝ) (L h : ℕ) [NeZero L] :=
  polaronR d U ^ 2 * (Z.minimum U L (torusSites d L-h) +
    a₀ * exchangeJ U * torusSites d L + 2*d.toReal*h) / volume d U L

theorem scaled_limit (hu : 0 < U) (he : Z.Limit U a₀ e)
    {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {k : ℕ → ℕ}
    (hk : ∀ n, k n ≤ torusSites d (side n))
    (hden : Tendsto (fun n => holeDensity d (side n) (k n)) atTop (𝓝 δ)) :
    Tendsto (fun n => scaled Z U a₀ (side n) (k n)) atTop
      (𝓝 (e (δ * polaronR d U ^ d.toNat))) := by
  have hr := polaronR_pos d hu
  have hv := pow_pos hr d.toNat
  have hx : δ * polaronR d U ^ d.toNat ∈ domain d U :=
    ⟨(neg_nonpos.mpr hv.le).trans (mul_nonneg hd.1 hv.le),mul_le_of_le_one_left hv.le hd.2⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨τ,ht,h⟩ := he.2 _ hx _ (half_pos hη)
  filter_upwards [side_top.eventually h,
    Metric.tendsto_nhds.mp (hden.mul_const (polaronR d U ^ d.toNat)) _ ht] with n hn hρ
  let N := torusSites d (side n)
  have hsub : (N:ℝ)-((N-k n:ℕ):ℝ) = k n := by rw [Nat.cast_sub (hk n)]; ring
  have hh := hn (side_size n) (N-k n) (by unfold N; omega)
  dsimp only at hh
  rw [hsub] at hh
  rw [Real.dist_eq] at hρ ⊢
  refine lt_of_le_of_lt (hh ?_) (half_lt_self hη)
  rw [volume,div_div_eq_mul_div,mul_div_right_comm]
  exact hρ

lemma scaled_cost (hl : 3 ≤ L) (hu : Budget d U C₀) (hc : 0 ≤ C₀)
    (hco : CostAt Z U C₀ ε L) (hh : h ≤ torusSites d L) (a₀ : ℝ) :
    |scaled Z U a₀ L h - scaled Z U a₀ L 0 - finiteEnergy d (exchangeJ U) L h / exchangeJ U|
      ≤ shortFactor d C₀ * holeDensity d L h + 2 * ε := by
  have hp : 0 < U := by linarith only [hu.1]
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hn := torusSites_pos_real d (L := L)
  have hr := polaronR_pos d hp
  have h₁ := abs_le.mp (compare hl hu hc hco hh)
  have h₀ := abs_le.mp (compare hl hu hc hco (Nat.zero_le _))
  have eq (k : ℕ) : scaled Z U a₀ L k =
      (Z.minimum U L (torusSites d L-k) + a₀*exchangeJ U*torusSites d L +
        2*d.toReal*k) / (torusSites d L:ℝ) / exchangeJ U := by
    rw [scaled,volume,div_div_eq_mul_div,mul_right_comm,FixedU.radius_identity d hp,exchangeJ]
    field_simp
  rw [eq,eq,finiteEnergy,dite_eq_right (NeZero.ne L),
    show 4 / exchangeJ U = U from exchange_of_inverse U,← sub_div,
    ← sub_div,← sub_div,← sub_div,abs_div,abs_of_pos hj,abs_div,abs_of_pos hn,
    div_le_iff₀ hj,div_le_iff₀ hn,abs_le]
  unfold torusY HubbardCoexistence.excessY holeDensity
  rw [mul_right_comm _ (exchangeJ U),add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  unfold loss at h₀ h₁
  push_cast at h₀ ⊢
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2]

theorem compare_limit (hu : Budget d U C₀) (hc : 0 ≤ C₀)
    (hco : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → CostAt Z U C₀ ε L)
    (he : Z.Limit U a₀ e) {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) :
    |e (δ * polaronR d U ^ d.toNat) - energy d (exchangeJ U) δ / exchangeJ U| ≤
    shortFactor d C₀ * δ + 2 * ε := by
  have hp : 0 < U := by linarith only [hu.1]
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hρ := density_rounded d hd.1
  have ht := scaled_limit hp he hd (rounded_le d hd) hρ
  have h₀ := scaled_limit hp he (δ := 0) ⟨le_rfl,zero_le_one⟩ (k := fun _ => 0)
    (fun _ => Nat.zero_le _) (by simp [holeDensity])
  rw [zero_mul,Low.limit_zero hp he] at h₀
  have h₁ := (thermodynamic d hj).1 δ hd side (rounded d δ)
    (fun i => ⟨side_size i,rounded_le d hd i⟩) side_top hρ
  have h₂ := ((ht.sub h₀).sub (h₁.div_const (exchangeJ U))).abs
  rw [sub_zero] at h₂
  refine le_of_tendsto_of_tendsto h₂ ((hρ.const_mul (shortFactor d C₀)).add_const (2*ε)) ?_
  filter_upwards [side_top.eventually hco] with n hn
  exact scaled_cost ((by decide : 3 ≤ 4).trans (side_size n).1) hu hc
    (hn (side_size n)) (rounded_le d hd n) a₀

end ExactHubbard.Leaf
