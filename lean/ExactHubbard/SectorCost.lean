-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ModeEnergy
public import ExactHubbard.Steps
public import ExactHubbard.Templates
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L : ℕ} [NeZero L]
  {Z : Interaction d} {U B C₀ ε : ℝ}

lemma adjacent (hB : 0 ≤ B) (hl : 3 ≤ L)
    (hF : ∀ x, siteMass (pieces Z U L) x ≤ B)
    (i : ℕ) (hi : i < 2 * torusSites d L) :
    let E := Z.minimum U L
    let C := 8*B*Real.sqrt (torusSites d L)
    let N := (2 * torusSites d L : ℕ)
    (E i - E (i+1) ≤ C * (Real.sqrt ((i:ℝ)+1) - Real.sqrt i)) ∧
    (E (i+1) - E i ≤ C * (Real.sqrt (N-i:ℝ) - Real.sqrt (N-((i:ℝ)+1)))) := by
  have ho := fun S => (local_pieces Z U hl S).outside
  have hp := (torusSites_pos_real (L := L) d).le
  constructor
  · obtain ⟨ψ,hψ,h1,he⟩ := has_ground Z U (show i+1 ≤ 2 * torusSites d L from hi)
    have h := step_bound (T := annihilate) hB hF (fun p S hs => (ho S p.1 hs p.2).1)
      (fun p => onorm_annihilate_le p) h1 (remove_count hψ) (remove_mem hψ)
    rw [pieces_total,he,Nat.cast_succ] at h
    exact difference_cost hB hp (Nat.cast_nonneg i) h
  · obtain ⟨ψ,hψ,h1,he⟩ := has_ground Z U hi.le
    have h := step_bound (T := create) hB hF (fun p S hs => (ho S p.1 hs p.2).2)
      (fun p => onorm_create_le p) h1 (add_count hψ) (add_mem hψ)
    rw [pieces_total,he] at h
    let N := 2 * torusSites d L
    have hx : 0 ≤ (N:ℝ)-((i:ℝ)+1) := sub_nonneg.mpr (by exact_mod_cast hi)
    have ht := difference_cost (E := Z.minimum U L (i+1) - Z.minimum U L i) hB hp hx
    rw [show (N:ℝ)-((i:ℝ)+1)+1 = N-i by ring] at ht
    exact ht h

lemma cost_diff (hB : 0 ≤ B) (hl : 3 ≤ L)
    (hF : ∀ x, siteMass (pieces Z U L) x ≤ B)
    {m n : ℕ} (hn : n ≤ 2 * torusSites d L) (hm : m ≤ 2 * torusSites d L) :
    |Z.minimum U L n - Z.minimum U L m| ≤
      8*B*Real.sqrt (torusSites d L) * Real.sqrt |(n:ℝ)-m| := by
  have h₁ := fun i hi => (adjacent hB hl hF i hi).1
  have h₂ := fun i hi => (adjacent hB hl hF i hi).2
  have hc : 0 ≤ 8*B*Real.sqrt (torusSites d L) := by positivity
  rcases le_total m n with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hx) : (0:ℝ) ≤ n-m)]
    exact telescope hc hx hn h₁ h₂
  · rw [abs_sub_comm,abs_sub_comm (n:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hx) : (0:ℝ) ≤ m-n)]
    exact telescope hc hx hm h₁ h₂

theorem equicont (hu : 0 < U) (hc : 0 < C₀) (he : 0 ≤ ε) (hz : Z.Bounds U C₀ ε) :
    Equicont d (8*budget d U C₀ ε) (raw Z U) := by
  filter_upwards [hz.2.2] with L hL
  intro hl n hn m hm
  have : NeZero L := ⟨even_size_ne_zero hl⟩
  have h₃ := (by decide : 3 ≤ 4).trans hl.1
  have h := cost_diff (budget_pos d hu hc he).le h₃ (mass_bound hu hc h₃ (hL hl)) hn hm
  have hp := torusSites_pos_real (L := L) d
  rw [raw_eq,raw_eq,← sub_div,abs_div,abs_of_pos hp,modCost,dens,dens,
    ← sub_div,abs_div,abs_of_pos hp,Real.sqrt_div (abs_nonneg _)]
  apply (div_le_div_of_nonneg_right h hp.le).trans_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

end ExactHubbard.Full
