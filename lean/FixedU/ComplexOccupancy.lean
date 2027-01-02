-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceLoad
public import WeakExchange.AbsorbHot
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] {ε : ℝ}

lemma norm_parts (z : ℂ) : ‖z‖^2 = ‖z.re‖^2 + ‖z.im‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

lemma kinetic_parts (Y : Region d L) (f : TJConf (V d L) → ℂ) :
    kinetic d Y f = kinetic d Y (fun η => (f η).re) + kinetic d Y (fun η => (f η).im) := by
  unfold kinetic ordCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · exact norm_parts _
  · rw [norm_parts]
    simp [Complex.real_smul]
    ring
  · ring

lemma occupation_parts (Y : Region d L) (f : TJConf (V d L) → ℂ) :
    occupation d Y f = occupation d Y (fun η => (f η).re) + occupation d Y (fun η => (f η).im) := by
  unfold occupation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [norm_parts,mul_add]

lemma mass_parts (f : TJConf (V d L) → ℂ) :
    nsq f = nsq (fun η => (f η).re) + nsq (fun η => (f η).im) := by
  simp only [nsq,norm_parts,Finset.sum_add_distrib]

theorem complex_cube_occupation (d : Dim) (he : 0 < ε) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L q : ℕ} [NeZero L], 3 ≤ L → q ≤ L →
    ∀ {R : ℝ}, R₀ ≤ R → 1 ≤ (q : ℝ) / R →
    ∀ (a : V d L) (f : TJConf (V d L) → ℂ),
      occupation d (cube q a) f ≤ ε * (R^2 * kinetic d (cube q a) f) +
        C * ((q:ℝ)/R)^d.toNat * nsq f := by
  obtain ⟨C,R₀,hc,hr,h⟩ := Absorb.occupation_cube_eps d he
  refine ⟨C,R₀,hc,hr,?_⟩
  intro L q inst hL hq R hR hs a f
  rw [occupation_parts,kinetic_parts,mass_parts]
  linarith only [h hL hq hR hs a (fun η => (f η).re),h hL hq hR hs a (fun η => (f η).im)]

lemma singlets_linear (ht : IsEvenTorusSize L) (I : Region d L)
    (f : TJConf (V d L) → ℂ) : singlets d I f ≤ d.toReal * I.card * nsq f := by
  have hb := internal_count d ht.1 I
  have hc : ((bonds d L I).card:ℝ) ≤ 2 * d.toReal * I.card :=
    hb ▸ le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hh := Finset.sum_le_sum (s := bonds d L I) fun e _ => CubeTrial.qf_singletMat_le e.1 e.2 f
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have hn : 0 ≤ nsq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold singlets
  linarith only [hh,mul_le_mul_of_nonneg_right hc hn]

end FixedU
