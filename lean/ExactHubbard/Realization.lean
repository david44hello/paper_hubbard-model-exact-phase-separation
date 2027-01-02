-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CountedInput
public import ExactHubbard.GluingTrial
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Region d L}
    {τ R w ς : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : Gluing R w ς kc s r K H)
    {U a₀ μ p C₀ ε D : ℝ} {Z : Interaction d} {f f' : Ensemble d L}
    {col : V d L → Bool}
    {n : ℕ} {g : TJConf (V d L) → ℝ} {t : ℝ} {rec₁ : Recorded d L n}

/-- A projected recording, with different total hole counts stored orthogonally. -/
def Records (g : TJConf (V d L) → ℝ) (f : Ensemble d L)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) : Prop :=
  ∃ (n : ℕ) (rec₁ : Recorded d L n), f.RecordedBy rec₁ ∧
    ∀ x y, ⟪F x,F y⟫_ℂ =
      ⟪byNumber (projectedFamily rec₁ g) x,byNumber (projectedFamily rec₁ g) y⟫_ℂ

lemma records_sectors (hr : f.RecordedBy rec₁) (g : TJConf (V d L) → ℝ) :
    Records g f (byNumber (projectedFamily rec₁ g)) :=
  ⟨_,rec₁,hr,fun _ _ => rfl⟩

lemma records_fixed (hr : f.RecordedBy rec₁)
    (hf : SectorMixture (projectedFamily rec₁ g)) : Records g f (projectedFamily rec₁ g) := by
  refine ⟨_,rec₁,hr,?_⟩
  intro x y
  rw [byNumber_inner]
  split
  · rfl
  exact hf.inner (by assumption)

theorem realized (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (ht : t*t = 1) (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hτ : 0 < τ) (h : Records g f s.wave) :
    Realizes f s col t := by
  obtain ⟨n,rec₁,hr,hh⟩ := h
  refine ⟨OuterIdx A f,inferInstance,physicalRead A col t f s.cell,
    instrument_represents hτ s.disjoint s.outside _ _ (outer_eval A col ht f),
    carried_read _ _ _ _ _,?_⟩
  intro ω
  have he : SameForm (recordedSector A col t f) (fun i ζ => s.wave ζ i) := by
    apply form_of_entries
    intro x y
    rw [← PiLp.inner_apply,hh]
    rw [PiLp.inner_apply]
    exact (sector_form A hr hc ht hL hg).entry x y
  have hmap := he.map (sample s.cell ω)
  have hs : localRows A (interiorSign (d := d) col t A)
      (split (d := d) A (physicalRead A col t f s.cell ω)) =
      fun i => sample s.cell ω (recordedSector A col t f i) :=
    funext fun i => sampled_sector A s.disjoint s.outside col t f s.cell ω i
  rw [hs]
  simp_rw [sample_coord] at hmap
  exact hmap

lemma real_of_complex {F : TJConf (V d L) → EuclideanSpace ℂ κ}
    {F' : TJConf (V d L) → EuclideanSpace ℂ κ'}
    (h : complexReduced A F = complexReduced A F') : SameReducedState A F F' := by
  funext x y
  have he := congrArg Complex.re (congrFun (congrFun h x) y)
  simpa only [reducedDensity,complexReduced,Complex.re_sum,Complex.re_ofReal_mul,
    euclid_inner_real_eq_re] using he

end ExactHubbard.Coherent
