-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TopEvent
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {ν U t : ℝ} {P : Setup d ν} {W : Plan P U} {L : ℕ} [NeZero L]
  {r : V d L} {g : Occupation d L → ℝ}

lemma translate_sector {n : ℕ} {ψ : Vec d L} (r : V d L) (g : Occupation d L → ℝ)
    (h : ψ ∈ electronSector (V d L × Fin 2) n) :
    pull (shiftO (d := d) r) g ψ ∈ electronSector (V d L × Fin 2) n := by
  intro X hx
  rw [pull_apply,h _ (by rwa [Finset.card_map]),mul_zero]

lemma translate_restrict (Q : Series d) : Covariant (restrict Q L) := by
  intro r g hg S
  have hc : (shiftS (d := d) r S).card = S.card :=
    Finset.card_map (s := S) (Equiv.addLeft r).toEmbedding
  rw [restrict,restrict,hc]
  split
  · exact translate_term hg _ S
  · exact Transports.zero _ _

lemma translate_core (U : ℝ) (hl : 3 ≤ L) : Covariant (Pair.core d L U) := by
  intro r g hg S
  have hc : (shiftS (d := d) r S).card = S.card :=
    Finset.card_map (s := S) (Equiv.addLeft r).toEmbedding
  by_cases hs : S.card < L
  · rw [Pair.core_agrees U (by omega) S hs,Pair.core_agrees U (by omega)
      (shiftS (d := d) r S) (by omega),hc]
    exact translate_term hg _ S
  rw [Pair.core_zero (by omega),Pair.core_zero (by omega)]
  exact Transports.zero _ _

lemma translate_ham (Z : Interaction d) (U : ℝ) (hl : 3 ≤ L)
    (hg : shiftSigns (d := d) r g) :
    Transports (shiftO (d := d) r) g (Z.ham U L) (Z.ham U L) := by
  have hv : Covariant (Full.onsite d L U) := by
    intro r g hg S
    rw [← Full.dot_eq,← Full.dot_eq]
    exact translate_term hg _ _
  have h : Covariant (Full.pieces Z U L) := by
    intro r g hg S
    exact ((hv r g hg S).add (translate_core U hl r g hg S)).add
      ((translate_restrict Z.short r g hg S).add (translate_restrict Z.tail r g hg S))
  rw [← Full.pieces_total]
  exact h.total r hg

lemma translate_grand (Z : Interaction d) (hu : 0 < U) (a₀ μ : ℝ)
    (hl : 3 ≤ L) (hg : shiftSigns (d := d) r g) {n : ℕ} {ψ : Vec d L}
    (h : ψ ∈ electronSector (V d L × Fin 2) n) (hn : ‖ψ‖ = 1) :
    grand Z U a₀ μ Finset.univ 0 (pull (shiftO (d := d) r) g ψ) =
      grand Z U a₀ μ Finset.univ 0 ψ := by
  rw [grand_sector Z hu _ _ hl (translate_sector r g h) ((pull_norm hg ψ).trans hn),
    grand_sector Z hu _ _ hl h hn,(translate_ham Z U hl hg).eval hg]

lemma translated_missing (r x : V d L) (X : Occupation d L) :
    missing (d := d) {r+x} (X.map (shiftO (d := d) r).toEmbedding) =
      missing (d := d) {x} X := by
  rw [Layout.missing_site,Layout.missing_site]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (r+x,i) ∈ X.map (shiftO (d := d) r).toEmbedding ↔ (x,i) ∈ X := by
    change (shiftO (d := d) r).toEmbedding (x,i) ∈ X.map (shiftO (d := d) r).toEmbedding ↔ _
    exact Finset.mem_map' _
  exact if_congr he rfl rfl

lemma shifted_value (q Q : ℕ) (r a : V d L) (u : ℝ) (X : Occupation d L) :
    smooth (d := d) (fun x => blockCutoff d L q Q (r+a) x ^ 2) u
      (X.map (shiftO (d := d) r).toEmbedding) =
    smooth (d := d) (fun x => blockCutoff d L q Q a x ^ 2) u X := by
  unfold smooth
  congr 1
  refine (Equiv.sum_comp (Equiv.addLeft r) _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_left_app,translated_missing (d := d)]
  simp [blockCutoff,blockCutoff1D]

lemma translate_events (T : Scale W t) (hg : shiftSigns (d := d) r g)
    (ψ : Vec d L) (a : V d L) :
    T.Events (pull (shiftO (d := d) r) g ψ) a = T.Events ψ (r+a) := by
  unfold Scale.Events eventMass
  refine Eq.trans ?_ (Equiv.sum_comp (shiftO (d := d) r).finsetCongr _)
  refine Finset.sum_congr rfl fun X _ => ?_
  have he : (shiftO (d := d) r).finsetCongr X = X.map (shiftO (d := d) r).toEmbedding := rfl
  rw [he,shifted_value,pull_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq (g X),hg.1,one_mul]

end ExactHubbard.Space
