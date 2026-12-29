-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PureCore
public import ExactHubbard.TorusGrand
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L h : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

lemma balance (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) : expect (E d L) ψ = (h:ℝ) + expect (D d L) ψ := by
  have he := charge_sector (d := d) hψ
  have hh' : (torusSites d L:ℝ) - ((torusSites d L-h:ℕ):ℝ) = h := by
    rw [Nat.cast_sub hh]; ring
  rw [hh'] at he
  change (E d L - D d L) ψ = _ at he
  rw [← sub_eq_iff_eq_add]
  unfold expect
  rw [← Complex.sub_re,← inner_sub_right,← LinearMap.sub_apply,he,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hn]
  simp

lemma split (Z : Interaction d) (U : ℝ) (ψ : Vec d L) :
    expect (Z.ham U L) ψ = expect ((plain d L U).K U) ψ + expect (total (Z.term L)) ψ := by
  have he : Z.ham U L = (plain d L U).K U + total (Z.term L) := by
    rw [Interaction.ham,Rotation.K,plain]
    dsimp only
    rw [Assemble.core_total]
    abel
  rw [he,expect,LinearMap.add_apply,inner_add_right,Complex.add_re]
  rfl

def Budget (d : Dim) (U C₀ : ℝ) :=
  4 ≤ U ∧ 4*pairConst d ≤ U ∧ 8*shortFactor d C₀ ≤ U

lemma budget (d : Dim) (C₀ : ℝ) : ∀ᶠ U : ℝ in atTop, Budget d U C₀ :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))

def CostAt (Z : Interaction d) (U C₀ ε : ℝ) (L : ℕ) [NeZero L] :=
  ∀ ψ : Vec d L, ‖ψ‖ = 1 →
    |expect (total (Z.term L)) ψ| ≤
      shortFactor d C₀ * exchangeJ U * (expect (E d L) ψ + expect (D d L) ψ) +
      ε * exchangeJ U * torusSites d L

def loss (d : Dim) (L h : ℕ) (U C₀ ε : ℝ) :=
  shortFactor d C₀ * exchangeJ U * h + ε * exchangeJ U * torusSites d L

lemma lower_bound (hl : 3 ≤ L) (hu : Budget d U C₀) (hc : 0 ≤ C₀)
    (hcst : CostAt Z U C₀ ε L) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    torusF d L U h + U/4 * expect (D d L) ψ - loss d L h U C₀ ε ≤ expect (Z.ham U L) ψ := by
  have h₁ := plain_lower hl hu.1 hu.2.1 hh hψ hn
  have h₂ := (abs_le.mp (hcst ψ hn)).1
  rw [balance hh hψ hn] at h₂
  have hj : exchangeJ U ≤ 1 := (div_le_one (by linarith only [hu.1] : 0 < U)).mpr hu.1
  have ht : 2*(shortFactor d C₀ * exchangeJ U) ≤ U/4 := by
    have hs : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
    linarith only [hu.2.2,mul_le_of_le_one_right hs hj]
  have hd : 0 ≤ expect (D d L) ψ := by
    rw [double_mean]; exact Finset.sum_nonneg fun _ _ => by positivity
  rw [split]
  unfold loss
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht hd]

lemma compare (hl : 3 ≤ L) (hu : Budget d U C₀) (hc : 0 ≤ C₀)
    (hcst : CostAt Z U C₀ ε L) (hh : h ≤ torusSites d L) :
    |Z.minimum U L (torusSites d L-h) - torusF d L U h| ≤ loss d L h U C₀ ε := by
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector (tJOp (torusGraph d.toNat L) (exchangeJ U))
    _ (projected_nonzero d L h)
  have hzero : expect (D d L) ψ = 0 := by simp [expect,D_projected hψ.1]
  have he : expect ((plain d L U).K U) ψ = torusF d L U h := by
    rw [Rotation.K_expect,hzero,mul_zero,zero_add,expect,plain_on_projected U hψ.1]
    exact hg
  have hcost := (abs_le.mp (hcst ψ h1)).2
  rw [balance hh hψ.2 h1,hzero,add_zero,add_zero] at hcost
  have hb := variational (Z.ham U L) hψ.2 h1
  rw [split,he] at hb
  obtain ⟨φ,hφ,h2,hf⟩ := exists_groundVector (Z.ham U L) (sectorH d L h)
    ⟨ψ,hψ.2,by intro he; simp [he] at h1⟩
  have ha := lower_bound hl hu hc hcst hh hφ h2
  have hd : 0 ≤ expect (D d L) φ := by
    rw [double_mean]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hp : 0 ≤ U := by linarith only [hu.1]
  change |groundEnergy (Z.ham U L) (sectorH d L h) - torusF d L U h| ≤ _
  rw [abs_le]
  constructor
  · linarith only [ha,hf,mul_nonneg hp hd]
  · unfold loss; linarith only [hb,hcost]

end ExactHubbard.Leaf
