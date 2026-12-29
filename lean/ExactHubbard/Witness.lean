-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Model
public import WeakExchange.WhitneyGrid
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open FixedU.BeforeCut
open HubbardCoexistence.Phys

def unperturbed (d : Dim) : Probe d where
  range := 0
  recipe := fun _ => []
  shapes := by simp [Shapes]
  finite := by simp

@[simp] lemma no_terms (d : Dim) (L : ℕ) [NeZero L] (S : SetOfSites d L) :
    terms (unperturbed d) L S = 0 := by
  simp [terms, unperturbed, localTerm]

lemma allowed_unperturbed (d : Dim) (r : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    Allowed (unperturbed d) r η := by
  refine ⟨Nat.zero_le _, fun L inst _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro S
    simp [OutsideCommute, Commute, SemiconjBy]
  · intro S x y
    simp
  · intro t u _ S ψ
    ext X
    simp [Spin.pull_apply]
  · intro x
    simpa [onorm] using hη

/-- The excess energy from the uncentered operator agrees with the
centered convention exactly at every physical electron number. -/
lemma unperturbed_eq (d : Dim) (U : ℝ) (L h : ℕ) [NeZero L] (hh : h ≤ torusSites d L) :
    perturbedExcess (unperturbed d) U L h = hubExcess d U L h := by
  rw [perturbedExcess, dite_eq_right (NeZero.ne L), hubExcess_eq]
  simp only [perturbedE, total, no_terms, Finset.sum_const_zero, add_zero,
    ← raw_actual U hh, ← raw_actual U (Nat.zero_le (torusSites d L))]
  unfold rawH torusX HubbardCoexistence.excessX
  push_cast
  ring

lemma grid_witness (d : Dim) {q L : ℕ} [NeZero L] (hq : 0 < q) (hL : q ∣ L)
    {ε : ℝ} (hε : 0 ≤ ε) : Division (d := d) ε q (corners d L q) := by
  have ha : ∀ x : V d L, Whitney.cornerOf q x ∈ corners d L q :=
    fun x => Whitney.cornerOf_mem_corners x
  refine ⟨⟨_, ha 0⟩, fun _ hx _ hy hne =>
    Whitney.disjoint_cube_of_ne_corners hL hx hy hne, ?_⟩
  have h : (corners d L q).biUnion (cube q) = Finset.univ := by
    exact Finset.eq_univ_of_forall fun x =>
      Finset.mem_biUnion.mpr ⟨_, ha x, Whitney.mem_cube_cornerOf hq x⟩
  rw [h, Finset.card_univ, show Fintype.card (Sites d L) = torusSites d L by
    simp [Sites, Site, torusSites]]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)

/-- In each dimension, take any sufficiently large U and any cube side
in lattice sites. On arbitrarily large compatible even tori the density
constraint is attained by a strictly positive hole count and an actual
Hubbard ground state on a grid that covers the torus. -/
theorem physical_witness (d : Dim) {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1/2) :
    ∀ᶠ U : ℝ in atTop, ∀ q : ℕ, 0 < q → ∀ B : ℕ,
    ∃ L : ℕ, ∃ _ : NeZero L, B ≤ L ∧ IsEvenTorusSize L ∧ q ∣ L ∧
      Division (d := d) 0 q (corners d L q) ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ torusSites d L ∧ holeDensity d L h ∈ Band d U ν ∧
        ∃ ρ : Op d L, IsHubbardGround d L U h ρ := by
  have hr := HubbardSurface.Sec1.rhoStarConst_pos d
  filter_upwards [eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (density_small d hr)] with U hu hδ
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have eq : critical d U = rhoStarConst d * exchangeJ U ^ densExp d := by
    unfold critical
    have hx := length_vol d hj
    rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hx
    rw [hx]
  have hp : 0 < critical d U := by rw [eq]; positivity
  have hs : critical d U ≤ 1 := eq.le.trans hδ.2
  have hmid : critical d U / 2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have hlow : ν * critical d U < critical d U / 2 := by nlinarith
  have hhigh : critical d U / 2 < (1-ν) * critical d U := by nlinarith
  have hm := density_rounded d hmid.1
  obtain ⟨n, h⟩ := eventually_atTop.1
    ((hm.eventually (lt_mem_nhds hlow)).and (hm.eventually (gt_mem_nhds hhigh)))
  intro q hq B
  let j := q * (n+B+2) - 2
  have hx := Nat.le_mul_of_pos_left (n+B+2) hq
  have hj' : n ≤ j := by unfold j; omega
  have hd : q ∣ side j := ⟨2*(n+B+2), by
    unfold side j
    rw [← mul_assoc, mul_comm q 2, mul_assoc]
    omega⟩
  have hband : holeDensity d (side j) (rounded d (critical d U/2) j) ∈ Band d U ν :=
    ⟨(h j hj').1.le, (h j hj').2.le⟩
  refine ⟨side j, inferInstance, by unfold side j; omega, side_size j, hd,
    grid_witness d hq hd le_rfl, _, ?_, rounded_le d hmid j, hband,
    (ground_witness d _ _ U (exchangeJ U) (Perturbation.zero d)).1⟩
  have hpos := (mul_pos hn hp).trans_le hband.1
  by_contra! hz
  simp [holeDensity, Nat.eq_zero_of_le_zero hz] at hpos

end ExactHubbard
