-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TwoSides
public import ExactHubbard.Few
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ B ε μ p a₀ : ℝ} {Z : Interaction d}

structure AllowedAt (Z : Interaction d) (L : ℕ) [NeZero L] (U C₀ B ε μ : ℝ) : Prop where
  interaction : Z.BoundsAt U C₀ ε L
  large : 24 ≤ U
  cost : 4*Remove.allowance d C₀ ≤ U
  radius : 1 ≤ polaronR d U
  positive : 0 < C₀
  small : ε ∈ Set.Icc (0:ℝ) 1
  slope : μ ∈ Set.Icc (0:ℝ) B
  size : 3 ≤ L

lemma AllowedAt.pos (h : AllowedAt Z L U C₀ B ε μ) : 0 < U := by linarith only [h.large]

lemma clean_cost (h : AllowedAt Z L U C₀ B ε μ)
    (A : SetOfSites d L) (κ : V d L → ℝ)
    {f : Ensemble d L} (hf : Clean f A) (a₀ : ℝ) :
    f.energy Z U a₀ μ Finset.univ κ ≤ f.energy Z U a₀ μ A κ +
      f.energy Z U a₀ μ Aᶜ κ + 2 * cutFee d U C₀ A := by
  have hg : Clean f Aᶜ := fun x hx => hf x (by rwa [← border_compl A])
  have h₁ := part_clean h.interaction h.pos h.positive.le h.small.2 h.size f A a₀ μ κ hf
  have h₂ := part_clean h.interaction h.pos h.positive.le h.small.2 h.size f Aᶜ a₀ μ κ hg
  rw [show cutFee d U C₀ Aᶜ = cutFee d U C₀ A by rw [cutFee,cutFee,border_compl]] at h₂
  rw [← share_sum h.interaction f,← Finset.sum_add_sum_compl A]
  linarith only [h₁,h₂]

lemma joined_cost (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (A : SetOfSites d L) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (f g : Ensemble d L) :
    let T := clear A h.pos;
    -p * volume d U L - cost (d := d) U ε κ A ≤
      (T.applyTo f).energy Z U a₀ μ A κ + (T.applyTo g).energy Z U a₀ μ Aᶜ 0 +
      2 * cutFee d U C₀ A := by
  let κ' (x : V d L) := if x ∈ A then κ x else 0
  have hk' (x) : κ' x ∈ Set.Icc (0:ℝ) (U/4) := by
    unfold κ'; split
    · exact hk x
    · exact ⟨le_rfl,by linarith only [h.large]⟩
  obtain ⟨Ξ,hc,hf,hg⟩ := clean_splice h.pos A f g
  have h₁ := Remove.few_mixed d h.positive (by linarith only [h.large]) h.cost h.small
    h.interaction h.slope.1 hl κ' hk' Ξ
  have he : cost (d := d) U ε κ' Finset.univ = cost (d := d) U ε κ A := by
    unfold cost κ'
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [he] at h₁
  have h₂ := clean_cost h A κ' hc a₀
  rw [hf.energy Z U a₀ μ (κ' := κ) (fun x hx => ite_eq_left hx),
    hg.energy Z U a₀ μ (κ := κ') (κ' := 0)
      (fun x hx => ite_eq_right (Finset.mem_compl.mp hx))] at h₂
  exact h₁.trans h₂

theorem join_at (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (A : SetOfSites d L) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (f g : Ensemble d L) :
    let T := clear A h.pos;
    -p * volume d U L - cost (d := d) U ε κ A ≤
      f.energy Z U a₀ μ A κ + g.energy Z U a₀ μ Aᶜ 0 + 2 * cutFee d U C₀ A +
      Strip.removeCost d B C₀ * ((∑ x ∈ T.B, count f x) + ∑ x ∈ T.B, count g x) +
      4 * ε * regionVol (d := d) U T.S := by
  let T := clear A h.pos
  have h₁ := T.remove f h.interaction h.large h.positive.le h.radius h.size h.slope a₀ κ
    (fun x => (hk x).2) A
  have h₂ := T.remove g h.interaction h.large h.positive.le h.radius h.size h.slope a₀ 0
    (fun _ => by simp only [Pi.zero_apply]; linarith only [h.large]) Aᶜ
  have h₃ := joined_cost h hl A κ hk f g
  dsimp only at h₃ ⊢
  unfold T at h₁ h₂
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Join
