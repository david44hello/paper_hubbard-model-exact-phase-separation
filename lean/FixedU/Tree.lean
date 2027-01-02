-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Locality
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys Blocks
variable {d : Dim} {L : ℕ} [NeZero L]

lemma project_config (S : SetOfSites d L) (k : Key d L) (ψ : Vec d L) :
    projectionOp (V d L) (part (configKey (d := d) S) k ψ) =
      part (rawKey (d := d) S) k (projectionOp (V d L) ψ) := by
  ext X
  by_cases hX : NoDouble X
  · simp [projectionOp,part_apply,keys_equal S X hX,hX]
  · simp [projectionOp,part_apply,hX]

lemma project_raw (S : SetOfSites d L) (k : Key d L) (ψ : Vec d L) :
    projectionOp (V d L) (part (rawKey (d := d) S) k ψ) =
      part (configKey (d := d) S) k (projectionOp (V d L) ψ) := by
  ext X
  by_cases hX : NoDouble X
  · simp [projectionOp,part_apply,keys_equal S X hX,hX]
  · simp [projectionOp,part_apply,hX]

lemma compress_block {S : SetOfSites d L} {A : Op d L} (h : BlockLocal S A)
    (k : Key d L) (ψ : Vec d L) :
    compress (d := d) A (part (configKey (d := d) S) k ψ) =
      part (configKey (d := d) S) k (compress (d := d) A ψ) := by
  simp only [compress,Module.End.mul_apply]
  rw [project_config,h k,project_raw]

def boundedTerm (Z : Perturbation d) (S : SetOfSites d L) : Vec d L →L[ℂ] Vec d L :=
  LinearMap.toContinuousLinearMap (Z.term S)

theorem respects_term (Z : Perturbation d) (S : SetOfSites d L) :
    Respects (boundedTerm Z S) (configKey (d := d) S) := by
  have hf := compress_block (BlockLocal.of_recipe (d := d) S Z.short)
  have hr := compress_block (BlockLocal.of_recipe (d := d) S Z.tail)
  intro k ψ
  change (Z.first S + Z.rest S) (part _ k ψ) = part _ k ((Z.first S + Z.rest S) ψ)
  have h1 : Z.first S (part (configKey (d := d) S) k ψ) = part (configKey (d := d) S) k (Z.first S ψ) := hf k ψ
  have h2 : Z.rest S (part (configKey (d := d) S) k ψ) = part (configKey (d := d) S) k (Z.rest S ψ) := hr k ψ
  rw [LinearMap.add_apply,LinearMap.add_apply,h1,h2]
  ext i
  simp only [PiLp.add_apply,part_apply]
  split <;> simp

/-- Equality of keys fixes outside vacancies and exactly the number inside. -/
theorem same_key (S X Y : SetOfSites d L) :
    holeKey (d := d) S X = holeKey (d := d) S Y ↔
    X \ S = Y \ S ∧ (X ∩ S).card = (Y ∩ S).card := by
  have h1 := Finset.card_sdiff_add_card_inter X S
  have h2 := Finset.card_sdiff_add_card_inter Y S
  simp only [holeKey,Prod.mk.injEq,Fin.ext_iff]
  constructor
  · intro h
    rw [h.1] at h1
    exact ⟨h.1,by omega⟩
  · intro h
    rw [h.1] at h1
    exact ⟨h.1,by omega⟩

def oscillation (S : SetOfSites d L) (β : SetOfSites d L → ℝ) (X : SetOfSites d L) : ℝ :=
  osc (holeKey (d := d) S) β (holeKey (d := d) S X)

lemma lift_osc (S : SetOfSites d L) (β : SetOfSites d L → ℝ) (X : Occupation d L) :
    osc (configKey (d := d) S) (β ∘ vacant (d := d)) (configKey (d := d) S X) ≤
      oscillation (d := d) S β (vacant (d := d) X) := by
  refine osc_le ?_ (fun i j hi hj => le_osc (i := vacant (d := d) i)
    (j := vacant (d := d) j) hi hj)
  have h := le_osc (β := β) (key := holeKey (d := d) S)
    (i := vacant (d := d) X) rfl rfl
  exact (abs_nonneg _).trans h

def cost (Z : Perturbation d) (R : ℝ) (ψ : Vec d L) (β θ : SetOfSites d L → ℝ) : ℝ :=
  2 * R^2 * ∑ S : SetOfSites d L, onorm (d := d) (Z.term S) *
    ∑ X : Occupation d L, ‖maskHoles (d := d) θ ψ X‖^2 *
      oscillation (d := d) S β (vacant (d := d) X)^2

def zEnergy (Z : Perturbation d) (R : ℝ) (ψ : Vec d L) (θ : SetOfSites d L → ℝ) : ℝ :=
  R^2 * ∑ S : SetOfSites d L, expect (Z.term S) (maskHoles (d := d) θ ψ)

theorem split_z (Z : Perturbation d) (R : ℝ) (ψ : Vec d L) (β θ : SetOfSites d L → ℝ) :
    zEnergy Z R ψ (fun X => Real.cos (β X) * θ X) +
    zEnergy Z R ψ (fun X => Real.sin (β X) * θ X) ≤
      zEnergy Z R ψ θ + cost Z R ψ β θ := by
  let x := maskHoles (d := d) θ ψ
  have compose (f : ℝ → ℝ) : maskHoles (d := d) (fun X => f (β X) * θ X) ψ =
      mask (f ∘ β ∘ vacant (d := d)) x :=
    nest ψ (f ∘ β ∘ vacant (d := d)) (θ ∘ vacant (d := d))
  have per (S : SetOfSites d L) :
      expect (Z.term S) (maskHoles (d := d) (fun X => Real.cos (β X) * θ X) ψ) +
      expect (Z.term S) (maskHoles (d := d) (fun X => Real.sin (β X) * θ X) ψ) ≤
      expect (Z.term S) x + 2 * (onorm (d := d) (Z.term S) *
      ∑ X, ‖x X‖ ^ 2 * oscillation (d := d) S β (vacant (d := d) X)^2) := by
    rw [compose Real.cos,compose Real.sin,← mul_assoc]
    apply (node (respects_term Z S) x (β ∘ vacant (d := d))).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hlo := le_osc (β := β ∘ vacant (d := d)) (key := configKey (d := d) S) (i := X) rfl rfl
    exact pow_le_pow_left₀ ((abs_nonneg _).trans hlo) (lift_osc S β X) 2
  have h := Finset.sum_le_sum (s := Finset.univ) fun S _ => per S
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold zEnergy cost
  unfold x at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg R)]

/-- Lemma 3.3. Each node of a finite adaptive tree pays only for the mass
reaching it. Local terms may move several vacancies simultaneously. -/
theorem treeZ (Z : Perturbation d) (R : ℝ) (ψ : Vec d L) (T : LabelTree (SetOfSites d L)) :
    T.leaves (zEnergy Z R ψ) (fun _ => 1) ≤ zEnergy Z R ψ (fun _ => 1) +
      T.nodes (cost Z R ψ) (fun _ => 1) :=
  T.iterate _ _ (split_z Z R ψ) _

end FixedU
