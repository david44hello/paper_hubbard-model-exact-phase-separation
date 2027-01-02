-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Conjugation
public import FixedU.ProjectorLocal
public import FixedU.GeneratorMotion
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L}

def adPower (A B : Family d L) : ℕ → Family d L
  | 0 => B
  | k + 1 => bracket A (adPower A B k)

lemma SupportedFamily.power (ha : SupportedFamily A) (hb : SupportedFamily B) (k : ℕ) :
    SupportedFamily (adPower A B k) := by
  induction k with
  | zero => exact hb
  | succ _ ih => exact ha.bracket ih

lemma SupportedFamily.scale (ha : SupportedFamily A) (z : ℂ) : SupportedFamily (z • A) := by
  intro S
  exact ⟨.smul z (ha S).1,fun h => (ha S).2 (fun he => h (by simp [he]))⟩

lemma SupportedFamily.hasSum {f : ℕ → Family d L} (hf : ∀ i, SupportedFamily (f i))
    (hs : ∀ S, HasSum (fun k => LinearMap.toContinuousLinearMap (f k S))
      (LinearMap.toContinuousLinearMap (A S))) : SupportedFamily A := by
  intro S
  refine ⟨LocalOn.hasSum (fun i => (hf i S).1) (hs S),?_⟩
  intro hn
  by_contra hc
  have hz (i : ℕ) : f i S = 0 := by
    by_contra h
    exact hc ((hf i S).2 h)
  have he := (hs S).unique (show HasSum (fun k => LinearMap.toContinuousLinearMap (f k S)) 0
    from by simp [hz])
  exact hn (LinearMap.toContinuousLinearMap.injective (he.trans (map_zero _).symm))

abbrev clTotal (A : Family d L) := LinearMap.toContinuousLinearMap (total A)

lemma power_formula (ha : SupportedFamily A) (hb : SupportedFamily B) (k : ℕ) :
    clTotal (adPower A B k) = (AdSeries.ad (clTotal A) ^ k) (clTotal B) := by
  induction k with
  | zero => simp [adPower]
  | succ k ih =>
    have ht := total_bracket (A := A) (B := adPower A B k) (fun S => (ha S).1)
      (fun S => ((ha.power hb k) S).1.outside)
    rw [adPower,pow_succ',mul_apply_eq_comp,← ih,AdSeries.ad_apply]
    unfold clTotal
    rw [ht,map_sub,toCLM_mul,toCLM_mul]

theorem clm_complete (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) := inferInstance

/-- The operator exponential of a periodic neutral interaction acts on
the total Hamiltonian by the convergent series of local commutators. -/
theorem conjugation_sum (ha : SupportedFamily A) (hb : SupportedFamily B) :
    HasSum (fun k : ℕ => clTotal ((k.factorial:ℂ)⁻¹ • adPower A B k))
      (exp (clTotal A) * clTotal B * exp (-clTotal A)) := by
  have he (k : ℕ) : clTotal ((k.factorial:ℂ)⁻¹ • adPower A B k) =
      (k.factorial:ℂ)⁻¹ • ((AdSeries.ad (clTotal A) ^ k) (clTotal B)) := by
    rw [← power_formula ha hb]
    simp only [clTotal,total,Pi.smul_apply,← Finset.smul_sum,map_smul]
  simp_rw [he]
  let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
  exact AdSeries.conjugate (clTotal A) (clTotal B)

end BeforeCut

end FixedU
