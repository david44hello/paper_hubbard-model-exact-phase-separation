-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Complex version of the weighted trace argument in SquareTJ.ReductionStep1_2D.
module

public import SquareTJ.ReductionStep1_2D
public import FixedU.ComplexSupport
import all SquareTJ.ReductionStep1_2D
public import WeakExchange.Outside
import all HubbardDoping.Spin.OneCell
import all WeakExchange.CrudeSigma
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D (part_hi_flip_integral_le_loc)

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.NoRead SquareTJ.NoReadOutside2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

section WeightedTraceLoss2D

variable {L : ℕ} [NeZero L]

private def weightedStepCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x y : V) (η : TJConf V) : ℝ :=
  if η x = none then
    if η y = none then ϕ x ^ 2 * ‖f η‖ ^ 2
    else (1 / 2 : ℝ) * ‖ϕ y • f (swapAt x y η) - (ϕ x * holeSign s x y η) • f η‖ ^ 2
  else 0

private lemma weightedStepCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x y : V) (η : TJConf V) :
    0 ≤ weightedStepCost s ϕ f x y η := by
  unfold weightedStepCost; split_ifs <;> positivity

private def weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) : V → List V → TJConf V → ℝ
  | _, [], _ => 0
  | x, y :: l, η => weightedStepCost s ϕ f x y η + weightedWalkCost s ϕ f y l (swapAt x y η)

private lemma weightedWalkCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V) :
    0 ≤ weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (weightedStepCost_nonneg ..) (ih ..)

private def weightedPathCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) : V → List V → ℝ
  | _, [] => 0
  | x, y :: l => Outside.weightedOrdCost s ϕ x y f + weightedPathCost s ϕ f y l

private lemma sum_weightedWalkCost {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x : V) (l : List V) :
    ∑ η : TJConf V, weightedWalkCost s ϕ f x l η = weightedPathCost s ϕ f x l := by
  induction l generalizing x with
  | nil => simp [weightedWalkCost, weightedPathCost]
  | cons y l ih =>
    simp only [weightedWalkCost, weightedPathCost, Finset.sum_add_distrib]
    rw [Plaquette.sum_swapAt x y (weightedWalkCost s ϕ f y l), ih]
    rfl

/-- One-hole-scaled wave `f_Y` on the spectator-hole sector `Y`: equals `ϕ(u) • f(ζ)` whenever
`holes ζ = insert u Y` with `u ∉ Y`, and `0` otherwise. -/
private def sectorScale {V : Type*} [Fintype V] [DecidableEq V]
    (ϕ : V → ℝ) (f : TJConf V → ℂ) (Y : Finset V) (ζ : TJConf V) : ℂ :=
  if Y ⊆ holes ζ ∧ (holes ζ \ Y).card = 1 then
    (∑ z ∈ holes ζ \ Y, ϕ z) • f ζ
  else 0

private lemma sectorScale_eq_at {V : Type*} [Fintype V] [DecidableEq V]
    (ϕ : V → ℝ) (f : TJConf V → ℂ) {x : V} {η : TJConf V} (hx : η x = none) :
    sectorScale ϕ f ((holes η).erase x) η = ϕ x • f η := by
  have hx_mem : x ∈ holes η := by simp [holes, hx]
  have hsub : (holes η).erase x ⊆ holes η := Finset.erase_subset x (holes η)
  have hsdiff : holes η \ (holes η).erase x = {x} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩; by_contra hne; exact hnot ⟨hne, hz⟩
    · rintro rfl; exact ⟨hx_mem, fun h => h.1 rfl⟩
  simp [sectorScale, hsub, hsdiff]

private lemma stepCost_sectorScale_eq {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) {x y : V} {η : TJConf V}
    (hx : η x = none) (hy_ne : y ≠ x) :
    Plaquette.stepCost s x y (sectorScale ϕ f ((holes η).erase x)) η =
      weightedStepCost s ϕ f x y η := by
  set Y := (holes η).erase x
  have hfη : sectorScale ϕ f Y η = ϕ x • f η := sectorScale_eq_at ϕ f hx
  unfold Plaquette.stepCost weightedStepCost
  simp only [hx, ↓reduceIte]
  by_cases hy : η y = none
  · simp only [hy, ↓reduceIte, hfη, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · simp only [hy, ↓reduceIte, hfη]
    have hyn : y ∉ Y := by simp [Y, holes, hy]
    have hswap_y : swapAt x y η y = none := by rw [Plaquette.swapAt_right, hx]
    have hY_eq : (holes (swapAt x y η)).erase y = Y :=
      Plaquette.erase_holes_swapAt hx hyn
    have hfswap : sectorScale ϕ f Y (swapAt x y η) = ϕ y • f (swapAt x y η) := by
      rw [← hY_eq]; exact sectorScale_eq_at ϕ f hswap_y
    rw [hfswap]
    have halg : ϕ y • f (swapAt x y η) - holeSign s x y η • (ϕ x • f η) =
        ϕ y • f (swapAt x y η) - (ϕ x * holeSign s x y η) • f η := by
      rw [smul_smul, mul_comm (holeSign s x y η)]
    rw [halg]

private lemma walkCost_sectorScale_eq {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V)
    (hW : Plaquette.IsWalk R x l) (hx : η x = none) (hclear : ∀ y ∈ l, y ∉ (holes η).erase x) :
    Plaquette.walkCost s (sectorScale ϕ f ((holes η).erase x)) x l η =
      weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => simp [Plaquette.walkCost, weightedWalkCost]
  | cons y l ih =>
    have hxy : x ≠ y := hirr x y hW.1
    have hy : y ∉ (holes η).erase x := hclear y List.mem_cons_self
    have hY_eq : (holes (swapAt x y η)).erase y = (holes η).erase x :=
      Plaquette.erase_holes_swapAt hx hy
    simp only [Plaquette.walkCost, weightedWalkCost]
    rw [stepCost_sectorScale_eq s ϕ f hx hxy.symm, ← hY_eq]
    congr 1
    exact ih y (swapAt x y η) hW.2 (by rw [Plaquette.swapAt_right, hx]) fun z hz => by
      rw [hY_eq]; exact hclear z (List.mem_cons_of_mem y hz)

private lemma weighted_walk_blocked {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) (x : V) (l : List V) (η : TJConf V)
    (hW : Plaquette.IsWalk R x l) (hx : η x = none) (hl : ∃ y ∈ l, y ∈ (holes η).erase x) :
    ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 ≤
      2 * (l.length : ℝ) * weightedWalkCost s ϕ f x l η := by
  induction l generalizing x η with
  | nil => simp at hl
  | cons y l ih =>
    have hxy : x ≠ y := hirr x y hW.1
    by_cases hy : y ∈ (holes η).erase x
    · have hyn : η y = none := Plaquette.mem_holes.mp (Finset.mem_of_mem_erase hy)
      have h1 : weightedStepCost s ϕ f x y η = ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 := by
        rw [← stepCost_sectorScale_eq s ϕ f hx hxy.symm]
        simp [Plaquette.stepCost, hx, hyn]
      have h2 := weightedWalkCost_nonneg s ϕ f y l (swapAt x y η)
      simp only [weightedWalkCost, List.length_cons, h1]
      push_cast
      have h3 : (0 : ℝ) ≤ (l.length : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ ‖sectorScale ϕ f ((holes η).erase x) η‖ ^ 2 := by positivity
      nlinarith [mul_nonneg h3 h4, mul_nonneg h3 h2]
    · have hZ := Plaquette.erase_holes_swapAt hx hy
      have h2 := ih y (swapAt x y η) hW.2 (by rw [Plaquette.swapAt_right, hx]) (by
        obtain ⟨z, hz, hz'⟩ := hl
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hz' hy
        · exact ⟨z, hz, by rw [hZ]; exact hz'⟩)
      rw [hZ] at h2
      have h1 := Plaquette.covariant_step s (sectorScale ϕ f ((holes η).erase x)) hx hy
      rw [stepCost_sectorScale_eq s ϕ f hx hxy.symm] at h1
      rw [← norm_neg, neg_sub] at h1
      rw [← Plaquette.norm_spectSign_smul s ((holes η).erase x) y] at h2
      have h3 := Plaquette.norm_add_sq_le_of (weightedWalkCost_nonneg s ϕ f y l _) h1 h2
      rw [sub_add_cancel, Plaquette.norm_spectSign_smul] at h3
      simpa only [weightedWalkCost, List.length_cons] using h3

/-- **Exact zero-Lipschitz-error weighted closed-loop singlet bound**:
for any closed walks `l₁, l₂` as in `Plaquette.singletIn_le_of_loops` with `IsWalk`,
`ϕ(x)² * singletIn i j (η x = none) f ≤ n * (2 * weightedPathCost s ϕ f x l₁ + weightedPathCost s ϕ f x l₂)`. -/
private lemma weighted_singletIn_le_of_loops {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (hirr : ∀ u v, R u v → u ≠ v)
    (s : SignRule V) (ϕ : V → ℝ) (f : TJConf V → ℂ) {x i j k : V} {l₁ l₂ : List V}
    {n : ℕ} (hW1 : Plaquette.IsWalk R x l₁) (hW2 : Plaquette.IsWalk R x l₂)
    (hn1 : l₁.length ≤ n) (hn2 : l₂.length ≤ n)
    (he1 : Plaquette.walkLast x l₁ = x) (he2 : Plaquette.walkLast x l₂ = x)
    (hP1 : Plaquette.walkPerm x l₁ i = j ∧ Plaquette.walkPerm x l₁ j = k ∧
      Plaquette.walkPerm x l₁ k = i ∧
      ∀ z, z ≠ i → z ≠ j → z ≠ k → Plaquette.walkPerm x l₁ z = z)
    (hP2 : Plaquette.walkPerm x l₂ k = j ∧ Plaquette.walkPerm x l₂ j = i ∧
      Plaquette.walkPerm x l₂ i = k ∧
      ∀ z, z ≠ k → z ≠ j → z ≠ i → Plaquette.walkPerm x l₂ z = z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hkx : k ≠ x) (hk : k ∈ l₁)
    (hsub : ∀ y ∈ l₂, y ∈ l₁) :
    ϕ x ^ 2 * singletIn i j (fun η => η x = none) f ≤
      (n : ℝ) * (2 * weightedPathCost s ϕ f x l₁ + weightedPathCost s ϕ f x l₂) := by
  have key : ∀ η : TJConf V,
      (if η x = none ∧ η i ≠ none ∧ η j ≠ none then
        ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) else 0) ≤
      (n : ℝ) * (weightedWalkCost s ϕ f x l₁ η +
        weightedWalkCost s ϕ f x l₁ (swapAt i j η) + weightedWalkCost s ϕ f x l₂ η) := by
    intro η
    have c1 := weightedWalkCost_nonneg s ϕ f x l₁ η
    have c2 := weightedWalkCost_nonneg s ϕ f x l₁ (swapAt i j η)
    have c3 := weightedWalkCost_nonneg s ϕ f x l₂ η
    have hn1' : (l₁.length : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (l₂.length : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) ≤ n := by positivity
    split_ifs with h
    swap
    · positivity
    obtain ⟨hx, hi, hj⟩ := h
    have hix : x ≠ i := fun e => hi (e ▸ hx)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    have hx' : swapAt i j η x = none := by
      rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hix hjx, hx]
    have hholes : holes (swapAt i j η) = holes η := by
      ext z
      simp only [Plaquette.mem_holes, swapAt, Function.comp_apply]
      by_cases hzi : z = i
      · subst hzi; simp [hi, hj]
      · by_cases hzj : z = j
        · subst hzj; simp [hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
    let ψ := sectorScale ϕ f ((holes η).erase x)
    have hψ_η : ψ η = ϕ x • f η := sectorScale_eq_at ϕ f hx
    have hψ_sw : ψ (swapAt i j η) = ϕ x • f (swapAt i j η) := by
      have heq : (holes (swapAt i j η)).erase x = (holes η).erase x := by rw [hholes]
      dsimp only [ψ]; rw [← heq]; exact sectorScale_eq_at ϕ f hx'
    have hdiff_eq : ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) =
        ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 := by
      rw [hψ_sw, hψ_η, ← smul_sub, norm_smul, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [hdiff_eq]
    by_cases hb : ∃ y ∈ l₁, y ∈ (holes η).erase x
    · have b1 := weighted_walk_blocked R hirr s ϕ f x l₁ η hW1 hx hb
      have b2 := weighted_walk_blocked R hirr s ϕ f x l₁ (swapAt i j η) hW1 hx'
        (by rw [hholes]; exact hb)
      rw [hholes] at b2
      have b1' := b1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c1)
      have b2' := b2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c2)
      have t1 : ‖ψ (swapAt i j η) - ψ η‖ ^ 2 ≤ (‖ψ (swapAt i j η)‖ + ‖ψ η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have p3 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₂ η := mul_nonneg hn0 c3
      nlinarith [sq_nonneg (‖ψ (swapAt i j η)‖ - ‖ψ η‖)]
    · push Not at hb
      have closed : ∀ {l : List V}, Plaquette.IsWalk R x l → Plaquette.walkLast x l = x →
          (∀ y ∈ l, y ∈ l₁) → (l.length : ℝ) ≤ (n : ℝ) →
          ‖ψ (η ∘ Plaquette.walkPerm x l) - ψ η‖ ^ 2 ≤
            2 * (n : ℝ) * weightedWalkCost s ϕ f x l η := by
        intro l hWl hl hs hln
        have hwc := Plaquette.walk_clear s ψ x l η hx fun y hy => hb y (hs y hy)
        rw [hl, ← smul_sub, Plaquette.norm_spectSign_smul] at hwc
        have heq_w : Plaquette.walkCost s ψ x l η = weightedWalkCost s ϕ f x l η :=
          walkCost_sectorScale_eq R hirr s ϕ f x l η hWl hx fun y hy => hb y (hs y hy)
        rw [heq_w] at hwc
        exact hwc.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hln zero_le_two) (weightedWalkCost_nonneg ..))
      have q1 := closed hW1 he1 (fun _ h => h) hn1'
      have q2 := closed hW2 he2 hsub hn2'
      have hkn : η k ≠ none := fun h => hb k hk (by simp [Plaquette.mem_holes, h, hkx])
      have p1 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₁ η := mul_nonneg hn0 c1
      have p2 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₁ (swapAt i j η) := mul_nonneg hn0 c2
      have p3 : 0 ≤ (n : ℝ) * weightedWalkCost s ϕ f x l₂ η := mul_nonneg hn0 c3
      rcases Plaquette.two_of_three hi hj hkn with e | e | e
      · have hsw_eq : swapAt i j η = η := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [e]
          · by_cases hzj : z = j
            · subst hzj; simp [e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
        rw [congrArg ψ hsw_eq, sub_self, norm_zero]
        nlinarith
      · have hsw_eq : swapAt i j η = η ∘ Plaquette.walkPerm x l₁ := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP1.1]
          · by_cases hzj : z = j
            · subst hzj; simp [hP1.2.1, e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP1.2.2.1, e]
              · rw [hP1.2.2.2 z hzi hzj hzk]
        rw [congrArg ψ hsw_eq]
        nlinarith
      · have hsw_eq : swapAt i j η = η ∘ Plaquette.walkPerm x l₂ := by
          funext z; simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP2.2.2.1, e]
          · by_cases hzj : z = j
            · subst hzj; simp [hP2.2.1]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP2.1, e]
              · rw [hP2.2.2.2 z hzk hzj hzi]
        rw [congrArg ψ hsw_eq]
        nlinarith
  have hsum := Finset.sum_le_sum fun η (_ : η ∈ Finset.univ) => key η
  have hlhs : ∑ η : TJConf V, (if η x = none ∧ η i ≠ none ∧ η j ≠ none then
      ϕ x ^ 2 * (‖f (swapAt i j η) - f η‖ ^ 2 / 4) else 0) =
      ϕ x ^ 2 * singletIn i j (fun η => η x = none) f := by
    unfold singletIn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
  rw [hlhs, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_weightedWalkCost, Plaquette.sum_swapAt i j (weightedWalkCost s ϕ f x l₁),
    sum_weightedWalkCost, sum_weightedWalkCost] at hsum
  linarith

private lemma sum_weightedPathCost_le (R : ℝ) (hR : 0 < R) (ϕ : Sites .d2 L → ℝ) (f : CWave .d2 L)
    {z : Sites .d2 L} {w : List (Sites .d2 L)}
    (hw : Plaquette.IsWalk (torusGraph 2 L).Adj z w) :
    ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + z) (w.map (x + ·)) ≤
      (w.length : ℝ) * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
  induction w generalizing z with
  | nil => simp [weightedPathCost]
  | cons y w ih =>
    simp only [List.map_cons, weightedPathCost, Finset.sum_add_distrib, List.length_cons]
    have hstep : ∑ x : Sites .d2 L, Outside.weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
        (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
      let g : Sites .d2 L → Sites .d2 L × Sites .d2 L := fun x => (x + z, x + y)
      have hinj : Set.InjOn g ((Finset.univ : Finset (Sites .d2 L)) : Set (Sites .d2 L)) :=
        fun x₁ _ x₂ _ h => add_right_cancel (Prod.mk.inj h).1
      have hsub : Finset.univ.image g ⊆ bonds .d2 L Finset.univ := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
        rw [bonds, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Plaquette.adj_add_left hw.1⟩
      have h1 : ∑ x : Sites .d2 L, Outside.weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
        rw [← Finset.sum_image (f := fun e : Sites .d2 L × Sites .d2 L =>
          Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Outside.weightedOrdCost_nonneg ..
      have h2 : (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f =
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
        change (1 / R ^ 2) * (R ^ 2 *
          ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) ϕ e.1 e.2 f) = _
        field_simp [hR.ne']
      linarith
    have hrest := ih hw.2
    push_cast
    linarith

private lemma weighted_singletIn_offsets_le_2d {b : ℕ} (hb : 1 ≤ b)
    (hL : 24 * (2 * b) + 2 * b + 6 < L) {R : ℝ} (hR : 0 < R)
    (ϕ : Sites .d2 L → ℝ) (f : CWave .d2 L)
    (u u' : Fin 2 → ℤ) (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h0 : u ≠ 0) (h0' : u' ≠ 0) (hne : u ≠ u') :
    ∑ x : Sites .d2 L, ϕ x ^ 2 *
      singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
        (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
        (fun η => η x = none) f ≤
    Loops.loopConst 2 * (b : ℝ) ^ 2 * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
  obtain ⟨l_tor, P, Q, R', hw1, hlen, ha1, ha2, ha3, ha4, hneq, hpr, hpu, hqu'⟩ :=
    Crude.exists_nat_torus_route (by decide : 2 ≤ 2) hL hu hu' h0 h0' hne
  let l_tor2 : List (Sites .d2 L) := l_tor
  let P2 : Sites .d2 L := P
  let Q2 : Sites .d2 L := Q
  let R2 : Sites .d2 L := R'
  let l₁ : List (Sites .d2 L) := Plaquette.loop 0 l_tor2 P2 Q2 R2
  let l₂ : List (Sites .d2 L) := Plaquette.loop 0 l_tor2 R2 Q2 P2
  have hsym : ∀ u₁ u₂ : Sites .d2 L, (torusGraph 2 L).Adj u₁ u₂ → (torusGraph 2 L).Adj u₂ u₁ :=
    fun _ _ h => h.symm
  have hW1 : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj 0 l₁ :=
    Plaquette.isWalk_loop hsym hw1 ha1 ha2 ha3 ha4
  have hW2 : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj 0 l₂ :=
    Plaquette.isWalk_loop hsym hw1 ha4.symm ha3.symm ha2.symm ha1.symm
  let n : ℕ := 24 * (2 * b) + 4
  have hlen2 : l_tor2.length ≤ 12 * (2 * b) := hlen
  have hN1 : l₁.length ≤ n := by
    have hl1 := Plaquette.length_loop (0 : Sites .d2 L) l_tor2 P2 Q2 R2
    dsimp only [l₁, n] at hl1 ⊢; omega
  have hN2 : l₂.length ≤ n := by
    have hl2 := Plaquette.length_loop (0 : Sites .d2 L) l_tor2 R2 Q2 P2
    dsimp only [l₂, n] at hl2 ⊢; omega
  have hN1' : (l₁.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN1
  have hN2' : (l₂.length : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN2
  have hpt : ∀ x : Sites .d2 L,
      ϕ x ^ 2 * singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
        (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
        (fun η => η x = none) f ≤
      (n : ℝ) * (2 * weightedPathCost (stdSign _) ϕ f (x + 0) (l₁.map (x + ·)) +
        weightedPathCost (stdSign _) ϕ f (x + 0) (l₂.map (x + ·))) := by
    intro x
    have inj : Function.Injective (x + · : Sites .d2 L → Sites .d2 L) := add_right_injective x
    have hadj_x : ∀ a b : Sites .d2 L, (torusGraph Dim.d2.toNat L).Adj a b →
        (torusGraph Dim.d2.toNat L).Adj (x + a) (x + b) :=
      fun _ _ h => Plaquette.adj_add_left (x := (x : Site 2 L)) h
    have hW1x : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0) (l₁.map (x + ·)) :=
      Plaquette.isWalk_map (x + ·) hadj_x hW1
    have hW2x : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0) (l₂.map (x + ·)) :=
      Plaquette.isWalk_map (x + ·) hadj_x hW2
    have e1 := Plaquette.loop_map (x + ·) 0 l_tor2 P2 Q2 R2
    have e2 := Plaquette.loop_map (x + ·) 0 l_tor2 R2 Q2 P2
    have el : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) = x + Plaquette.walkLast 0 l_tor2 :=
      Plaquette.walkLast_map (x + ·) 0 l_tor2
    have eg : ∀ z : Sites .d2 L, Plaquette.walkPerm (x + 0) (l_tor2.map (x + ·)) (x + z) =
        x + Plaquette.walkPerm 0 l_tor2 z :=
      fun z => Loops.walkPerm_map_inj inj 0 z l_tor2
    have h1 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + P2 := by rw [el]; exact inj.ne ha1.1
    have h2 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + Q2 := by rw [el]; exact inj.ne hneq
    have h3 : Plaquette.walkLast (x + 0) (l_tor2.map (x + ·)) ≠ x + R2 := by rw [el]; exact inj.ne ha4.1.symm
    have c1 := Loops.walkPerm_loop_conj h1 h2 h3 (inj.ne ha2.1) (inj.ne hpr) (inj.ne ha3.1)
    have c2 := Loops.walkPerm_loop_conj h3 h2 h1 (inj.ne ha3.1.symm)
      (inj.ne hpr.symm) (inj.ne ha2.1.symm)
    obtain ⟨k0, k1⟩ := Loops.walkPerm_mem_loop (p := x + P2) (q := x + Q2) h3
    have ginj := (Plaquette.walkPerm (0 : Sites .d2 L) l_tor2).injective
    rw [eg, eg, eg] at c1 c2
    rw [eg] at k0 k1
    have hW1x' : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0)
        (Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + P2) (x + Q2) (x + R2)) := by
      rw [e1]; exact hW1x
    have hW2x' : Plaquette.IsWalk (torusGraph Dim.d2.toNat L).Adj (x + 0)
        (Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + R2) (x + Q2) (x + P2)) := by
      rw [e2]; exact hW2x
    have hbase := weighted_singletIn_le_of_loops (torusGraph Dim.d2.toNat L).Adj (fun _ _ h => h.ne)
      (stdSign _) ϕ f (x := x + 0)
      (i := x + Plaquette.walkPerm 0 l_tor2 P2)
      (j := x + Plaquette.walkPerm 0 l_tor2 Q2)
      (k := x + Plaquette.walkPerm 0 l_tor2 R2)
      (l₁ := Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + P2) (x + Q2) (x + R2))
      (l₂ := Plaquette.loop (x + 0) (l_tor2.map (x + ·)) (x + R2) (x + Q2) (x + P2))
      (n := n) hW1x' hW2x'
      (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
      (Plaquette.walkLast_loop ..) (Plaquette.walkLast_loop ..) c1 c2
      (inj.ne (ginj.ne ha2.1)) (inj.ne (ginj.ne hpr)) (inj.ne (ginj.ne ha3.1)) k0 k1
      (fun y hy => Plaquette.mem_loop_symm hy)
    rw [e1, e2] at hbase
    have hpu' : Plaquette.walkPerm (0 : Sites .d2 L) l_tor2 P2 = (Plaquette.toTorus (L := L) u : Sites .d2 L) := hpu
    have hqu'' : Plaquette.walkPerm (0 : Sites .d2 L) l_tor2 Q2 = (Plaquette.toTorus (L := L) u' : Sites .d2 L) := hqu'
    rw [hpu', hqu''] at hbase
    simpa only [add_zero] using hbase
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hp1 := sum_weightedPathCost_le R hR ϕ f hW1
  have hp2 := sum_weightedPathCost_le R hR ϕ f hW2
  have hk_nn : 0 ≤ (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f :=
    mul_nonneg (by positivity) (Outside.weightedKinetic_nonneg R ϕ f)
  have h1 : ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + 0) (l₁.map (x + ·)) ≤
      (n : ℝ) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
    hp1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hN1' hk_nn)
  have h2 : ∑ x : Sites .d2 L, weightedPathCost (stdSign _) ϕ f (x + 0) (l₂.map (x + ·)) ≤
      (n : ℝ) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
    hp2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hN2' hk_nn)
  have hn_le : (n : ℝ) ≤ (24 * (2 : ℝ) + 4) * (b : ℝ) := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    dsimp only [n]; push_cast; nlinarith
  have hn_sq : 3 * (n : ℝ) ^ 2 ≤ Loops.loopConst 2 * (b : ℝ) ^ 2 := by
    unfold Loops.loopConst
    have hsq := pow_le_pow_left₀ (by positivity) hn_le 2
    rw [mul_pow] at hsq
    push_cast
    linarith
  calc
    ∑ x : Sites .d2 L, ϕ x ^ 2 *
        singletIn (x + (Plaquette.toTorus (L := L) u : Sites .d2 L))
          (x + (Plaquette.toTorus (L := L) u' : Sites .d2 L))
          (fun η => η x = none) f
      ≤ (n : ℝ) * (2 * ((n : ℝ) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f)) +
          (n : ℝ) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f)) :=
        hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (3 * (n : ℝ) ^ 2) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f) := by ring
    _ ≤ (Loops.loopConst 2 * (b : ℝ) ^ 2) * ((1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
        mul_le_mul_of_nonneg_right hn_sq hk_nn
    _ = Loops.loopConst 2 * (b : ℝ) ^ 2 * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by ring

set_option maxHeartbeats 1600000 in
/-- **Exact zero-Lipschitz-error weighted no-reading trace loss on a single `PartDraw .d2 L p l`**:
for ANY `D.complexAllowed` state `f`, ANY cutoff `ϕ : Sites .d2 L → [0, 1]`, `2 * l ≤ q`, `100 * l + 6 < L`,
`0 < τ`, `0 < R`:
`∫ ω, W_ω * (scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ ∂m ≤ (partLossConst / τ²) * (l / R)² * weightedKinetic .d2 R ϕ f`. -/
theorem part_weighted_traceLoss_le {q p l M : ℕ} [NeZero p]
    (D : Grid .d2 L q) {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : CWave .d2 L}
    (hf : D.complexAllowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (P : PartDraw .d2 L p l) (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    let Z := Outside.nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P f ω *
        (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace
          (partNoReadRegion τ P Z ω)ᶜ
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
  intro Z
  have hl : 1 ≤ l := hp.l_pos
  have h2l_pos : 1 ≤ 2 * l := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h4l_lt : 4 * l < L := by omega
  have hL_loop : 24 * (2 * (2 * l)) + 2 * (2 * l) + 6 < L := by omega
  let φ := f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  have htrace_eq : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      partSpinLabelWeight P φ ω *
        (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
      ∑ x : Sites .d2 L, ∑ X : Finset (Sites .d2 L),
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
          ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2
        else 0 := by
    intro ω
    let wt : Sites .d2 L → ℝ := fun x =>
      if x ∈ (partNoReadRegion τ P Z ω)ᶜ then ϕ x ^ 2 else 0
    have hloc : (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
        ∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
      change (Outside.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ = _
      rw [Outside.scalePair_localTrace]
      dsimp only [wt]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, partSpinLabelWeight_mul_partRawPair_trace P φ ω wt]
    calc
      ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2
        = ∑ X : Finset (Sites .d2 L), ∑ x : Sites .d2 L,
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2
            else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ X)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            dsimp only [wt]
            by_cases hR' : x ∈ partNoReadRegion τ P Z ω <;> simp [hx, hR']
          · intro x _ hx; simp [hx]
      _ = _ := Finset.sum_comm
  have hper_xX : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)),
      Integrable (fun ω =>
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m ∧
      (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
          ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      if x ∈ X then
        (1 / (τ ^ 2 * (l : ℝ) ^ 4)) * (ϕ x ^ 2 *
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X))
      else 0 := by
    intro x X
    by_cases hxX : x ∈ X
    · by_cases hsubZ : partCell P (partCellOf P x) ⊆ Z
      · have hint_lhs : Integrable (fun ω =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m := by
          refine integrable_part_by_region τ P Z
            (fun Ω₀ ω => if x ∈ X ∧ x ∉ Ω₀ then ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0)
            fun Ω₀ => ?_
          by_cases hcond : x ∈ X ∧ x ∉ Ω₀
          · simp only [ite_eq_left hcond]
            exact ((integral_ampl (partCellOf P) X (holeVec φ X) (holeVec_dummy φ X)).1).const_mul _
          · simp only [ite_eq_right hcond]; exact integrable_zero _ _ _
        obtain ⟨hint_rhs, hle_rhs⟩ :=
          part_hi_flip_integral_le_loc hp h2lL P X (holeVec φ X) (holeVec_dummy φ X) (partCellOf P x) hτ
        refine ⟨hint_lhs, ?_⟩
        have hpt_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
            (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ≤
            ϕ x ^ 2 * (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) then
              ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) := by
          intro ω
          by_cases hc : x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω
          · have hnot : ¬(((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                τ * ((partCell P (partCellOf P x)).card : ℝ) := fun hle_c =>
              hc.2 ((mem_partNoReadRegion_iff hp h2lL).mpr ⟨hsubZ, hle_c⟩)
            have hcard_le : (((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                ((ω (partCellOf P x)).2.card : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hlt : τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) := lt_of_lt_of_le (not_le.mp hnot) hcard_le
            rw [ite_eq_left hc, ite_eq_left hlt]
            exact le_rfl
          · rw [ite_eq_right hc]
            split_ifs <;> positivity
        rw [ite_eq_left hxX]
        have hstep1 : (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
            ϕ x ^ 2 * (1 / (τ ^ 2 * ((partCell P (partCellOf P x)).card : ℝ) ^ 2) *
              ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
                ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                  pairE p' q' (holeVec φ X)) := by
          calc
            (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
                ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m)
              ≤ ∫ ω, (ϕ x ^ 2 * (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                  ((ω (partCellOf P x)).2.card : ℝ) then
                ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0)) ∂m :=
                integral_mono hint_lhs (hint_rhs.const_mul (ϕ x ^ 2)) hpt_le
            _ = ϕ x ^ 2 * ∫ ω, (if τ * ((partCell P (partCellOf P x)).card : ℝ) <
                  ((ω (partCellOf P x)).2.card : ℝ) then
                ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) ∂m :=
                integral_const_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left hle_rhs (sq_nonneg _)
        have hcard : (l : ℝ) ^ 2 ≤ ((partCell P (partCellOf P x)).card : ℝ) := by
          exact_mod_cast partCell_card_ge hp h2lL P (partCellOf P x)
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
        have hsq : (l : ℝ) ^ 4 ≤ ((partCell P (partCellOf P x)).card : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hcard 2
          linarith [show ((l : ℝ) ^ 2) ^ 2 = (l : ℝ) ^ 4 by ring]
        have hinv : 1 / (τ ^ 2 * ((partCell P (partCellOf P x)).card : ℝ) ^ 2) ≤
            1 / (τ ^ 2 * (l : ℝ) ^ 4) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (sq_nonneg τ))
        have hsum_nn : 0 ≤ ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hsum_nn) (sq_nonneg (ϕ x))
        have h1' : ϕ x ^ 2 * (1 / (τ ^ 2 * (l : ℝ) ^ 4) *
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)) =
            1 / (τ ^ 2 * (l : ℝ) ^ 4) * (ϕ x ^ 2 *
              ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
                ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                  pairE p' q' (holeVec φ X)) := by ring
        exact hstep1.trans (h1.trans h1'.le)
      · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
              ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) = fun _ => 0 := by
          funext ω
          have hamp0 : partLabelAmp P φ ω X = 0 := by
            have hmk : ∀ η : TJConf (Sites .d2 L), holes η = X → φ η = 0 := fun η hη => by
              by_contra hne
              have hfne : f η ≠ 0 := hne
              have hx_holes : x ∈ holes η := hη.symm ▸ hxX
              exact hsubZ (partCell_hole_subset_nonVoidZone D (hf.1 η hfne) hp h2l P hx_holes)
            unfold partLabelAmp ampl
            refine Finset.sum_eq_zero fun σ _ => ?_
            rw [holeVec_eq]
            split_ifs with h
            · rw [hmk _ (by convert holes_mkConf X σ), mul_zero]
            · rw [mul_zero]
          simp [hamp0]
        rw [hzero]
        refine ⟨integrable_zero _ _ _, ?_⟩
        rw [integral_zero, ite_eq_left hxX]
        exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)))
    · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
            ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω; rw [ite_eq_right (fun h => hxX h.1)]
      rw [hzero, ite_eq_right hxX]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall htrace_eq)]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun X _ => (hper_xX x X).1]
  have hsum_int :
      (∑ x : Sites .d2 L,
        ∫ ω, (∑ X : Finset (Sites .d2 L),
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then
            ϕ x ^ 2 * ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun X _ => (hper_xX x X).1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have h1 := (hper_xX x X).2
    by_cases hxX : x ∈ X
    · simp only [hxX, ↓reduceIte] at h1 ⊢; linarith only [h1]
    · simp only [hxX, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
  let box : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(2 * l : ℤ)) (2 * l : ℤ)
  have hbox_mem : ∀ u : Fin 2 → ℤ, u ∈ box ↔ ∀ j : Fin 2, |u j| ≤ (2 * l : ℤ) := by
    intro u; simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (box ×ˢ box).filter fun r => r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2
  have hpairs_card : (pairs.card : ℝ) ≤ 625 * (l : ℝ) ^ 4 := by
    have h1 : pairs.card ≤ (box ×ˢ box).card := Finset.card_filter_le _ _
    have hbox_card : box.card = (4 * l + 1) ^ 2 := by
      dsimp only [box]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have h2 : pairs.card ≤ (4 * l + 1) ^ 4 := by
      calc pairs.card ≤ box.card * box.card := by simpa [Finset.card_product] using h1
        _ = ((4 * l + 1) ^ 2) * ((4 * l + 1) ^ 2) := by rw [hbox_card]
        _ = (4 * l + 1) ^ 4 := by ring
    have h3 : (4 * l + 1 : ℝ) ≤ 5 * (l : ℝ) := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have h4 : (pairs.card : ℝ) ≤ ((4 * l + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h2
    have h5 : ((4 * l + 1 : ℕ) : ℝ) ^ 4 ≤ (5 * (l : ℝ)) ^ 4 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) h3 4
    linarith [show (5 * (l : ℝ)) ^ 4 = 625 * (l : ℝ) ^ 4 by ring]
  let shift2 : (Fin 2 → ℤ) → Sites .d2 L := Plaquette.toTorus
  have hshift0 : shift2 0 = 0 := funext fun j => by change ((0 : ℤ) : ZMod L) = 0; simp
  have hcell_to_pairs : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)), x ∈ X →
      (∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
        ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
          pairE p' q' (holeVec φ X)) ≤
      ∑ uu ∈ pairs,
        let p' : Sites .d2 L := x + shift2 uu.1
        let q' : Sites .d2 L := x + shift2 uu.2
        if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
    intro x X hxX
    set S := cellSites (partCellOf P) X (partCellOf P x)
    let f_pq : Sites .d2 L × Sites .d2 L → ℝ := fun pq =>
      if pq.1 ∉ X ∧ pq.2 ∉ X then pairE pq.1 pq.2 (holeVec φ X) else 0
    have hf_nn : ∀ pq, 0 ≤ f_pq pq := fun pq => by
      dsimp only [f_pq]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
      · exact le_rfl
    let phi : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Sites .d2 L × Sites .d2 L := fun uu =>
      (x + shift2 uu.1, x + shift2 uu.2)
    have hinj : Set.InjOn phi (pairs : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
      intro uu₁ huu₁ uu₂ huu₂ heq
      have h1 : uu₁.1 ∈ box ∧ uu₁.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₁).1
      have h2 : uu₂.1 ∈ box ∧ uu₂.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₂).1
      have hfst : shift2 uu₁.1 = shift2 uu₂.1 := add_left_cancel (congrArg Prod.fst heq)
      have hsnd : shift2 uu₁.2 = shift2 uu₂.2 := add_left_cancel (congrArg Prod.snd heq)
      have hcoord_eq : ∀ (u w : Fin 2 → ℤ), u ∈ box → w ∈ box →
          shift2 u = shift2 w → u = w := by
        intro u w hu hw hzw
        funext j
        have huj := abs_le.mp ((hbox_mem u).mp hu j)
        have hwj := abs_le.mp ((hbox_mem w).mp hw j)
        have hz : ((u j - w j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun hzw j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < u j - w j ∧ u j - w j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact Prod.ext (hcoord_eq _ _ h1.1 h2.1 hfst) (hcoord_eq _ _ h1.2 h2.2 hsnd)
    have hsub : (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')) ⊆ pairs.image phi := by
      intro pq hpq
      rcases Finset.mem_biUnion.mp hpq with ⟨p', hpS, hpq'⟩
      rcases Finset.mem_image.mp hpq' with ⟨q', hqS, rfl⟩
      have hx_fc : x ∈ partCell P (partCellOf P x) := mem_partCell_partCellOf hp h2lL P x
      have hp_fc : p' ∈ partCell P (partCellOf P x) := cellSites_partCellOf_subset hp h2lL P X _ hpS
      have hq_fc : q' ∈ partCell P (partCellOf P x) :=
        cellSites_partCellOf_subset hp h2lL P X _ (Finset.mem_of_mem_erase hqS)
      have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
      have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
      have hne_pq : p' ≠ q' := (Finset.ne_of_mem_erase hqS).symm
      have hne_px : p' ≠ x := fun h => hp_nX (h ▸ hxX)
      have hne_qx : q' ≠ x := fun h => hq_nX (h ▸ hxX)
      obtain ⟨u, hu_bd, hu_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hp_fc
      obtain ⟨u', hu'_bd, hu'_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hq_fc
      have hp_eq : x + shift2 u = p' := hu_eq.symm
      have hq_eq : x + shift2 u' = q' := hu'_eq.symm
      refine Finset.mem_image.mpr ⟨(u, u'), ?_, Prod.ext hp_eq hq_eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hbox_mem u).mpr hu_bd, (hbox_mem u').mpr hu'_bd⟩,
        ?_, ?_, ?_⟩
      · intro h0; dsimp only at h0; apply hne_px; rw [← hp_eq, h0, hshift0, add_zero]
      · intro h0; dsimp only at h0; apply hne_qx; rw [← hq_eq, h0, hshift0, add_zero]
      · intro heq; dsimp only at heq; apply hne_pq; rw [← hp_eq, ← hq_eq, heq]
    have hlhs_eq :
        (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) =
        ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p' hpS => ?_
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => congrArg Prod.snd h)]
        refine Finset.sum_congr rfl fun q' hqS => ?_
        have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
        have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
        simp [f_pq, hp_nX, hq_nX]
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pq h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    change (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) ≤ _
    rw [hlhs_eq]
    calc
      ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq
        ≤ ∑ pq ∈ pairs.image phi, f_pq pq :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ => hf_nn pq
      _ = ∑ uu ∈ pairs, f_pq (phi uu) := Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  have hsum_all :
      (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
        if x ∈ X then
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
        else 0) ≤
      partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
    have hstep1 :
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0) ≤
        ∑ uu ∈ pairs, ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
      calc
        _ ≤ ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
              ∑ uu ∈ pairs,
                let p' : Sites .d2 L := x + shift2 uu.1
                let q' : Sites .d2 L := x + shift2 uu.2
                if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun X _ => ?_) (sq_nonneg _)
            by_cases hxX : x ∈ X
            · simp only [hxX, true_and, ↓reduceIte]; exact hcell_to_pairs x X hxX
            · simp [hxX]
        _ = ∑ x : Sites .d2 L, ∑ uu ∈ pairs, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
              let p' : Sites .d2 L := x + shift2 uu.1
              let q' : Sites .d2 L := x + shift2 uu.2
              if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
        _ = _ := Finset.sum_comm
    have hper_uu : ∀ uu ∈ pairs,
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) ≤
        Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
          Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
      intro uu huu
      obtain ⟨hmem_prod, hu1, hu2, hne⟩ := Finset.mem_filter.mp huu
      obtain ⟨hu1b, hu2b⟩ := Finset.mem_product.mp hmem_prod
      have hu1_bd := (hbox_mem uu.1).mp hu1b
      have hu2_bd := (hbox_mem uu.2).mp hu2b
      have hne_zmod : ∀ (w₁ w₂ : Fin 2 → ℤ), (∀ j, |w₁ j| ≤ (2 * l : ℤ)) →
          (∀ j, |w₂ j| ≤ (2 * l : ℤ)) → w₁ ≠ w₂ → shift2 w₁ ≠ shift2 w₂ := by
        intro w₁ w₂ hw₁ hw₂ hneq heq
        apply hneq; funext j
        have h1 := abs_le.mp (hw₁ j)
        have h2 := abs_le.mp (hw₂ j)
        have hz : ((w₁ j - w₂ j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun heq j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < w₁ j - w₂ j ∧ w₁ j - w₂ j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      have hz0 : ∀ j : Fin 2, |(0 : Fin 2 → ℤ) j| ≤ (2 * l : ℤ) := fun _ => by simp
      have h1_ne : shift2 uu.1 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.1 0 hu1_bd hz0 hu1
      have h2_ne : shift2 uu.2 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.2 0 hu2_bd hz0 hu2
      have h12_ne : shift2 uu.1 ≠ shift2 uu.2 := hne_zmod uu.1 uu.2 hu1_bd hu2_bd hne
      have hsing_eq : ∀ x : Sites .d2 L,
          (∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
          singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f := by
        intro x
        
        set p' : Sites .d2 L := x + shift2 uu.1
        set q' : Sites .d2 L := x + shift2 uu.2
        have hpq : p' ≠ q' := fun h => h12_ne (funext fun j => by
          have hc := congrFun h j; dsimp only [p', q', Pi.add_apply] at hc; exact add_left_cancel hc)
        have hxp : x ≠ p' := fun h => h1_ne (funext fun j => by
          have hc : x j + shift2 uu.1 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [p', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        have hxq : x ≠ q' := fun h => h2_ne (funext fun j => by
          have hc : x j + shift2 uu.2 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [q', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        rw [← singletIn_eq (stdSign (Sites .d2 L)) φ x p' q' hpq hxp hxq]
        let gX : Finset (Sites .d2 L) → ℝ := fun X =>
          if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0
        have hlhs : (∑ X : Finset (Sites .d2 L),
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
            ∑ X ∈ Finset.univ.filter (fun X : Finset (Sites .d2 L) => x ∈ X), gX X := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ => ?_
          dsimp only [gX]
          by_cases h1 : x ∈ X <;> by_cases h2 : p' ∉ X ∧ q' ∉ X <;> simp [h1, h2]
        have hrhs : (∑ Y : Finset (Sites .d2 L),
            if p' ∉ insert x Y ∧ q' ∉ insert x Y then
              pairE p' q' (amp (stdSign (Sites .d2 L)).sgn (holeVec φ) Y x) else 0) =
            ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Sites .d2 L) => x ∉ Y), gX (insert x Y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [pairE_amp]
          dsimp only [gX]
          by_cases hxY : x ∈ Y <;> by_cases h2 : p' ∉ insert x Y ∧ q' ∉ insert x Y <;>
            simp [hxY, h2]
        rw [hlhs, hrhs]
        symm
        refine Finset.sum_bij (fun Y _ => insert x Y) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 : x ∉ Y₁ := (Finset.mem_filter.mp hY₁).2
          have h2 : x ∉ Y₂ := (Finset.mem_filter.mp hY₂).2
          have := congrArg (fun T => T.erase x) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro X hX
          have hxX : x ∈ X := (Finset.mem_filter.mp hX).2
          exact ⟨X.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩,
            Finset.insert_erase hxX⟩
        · intro _ _; rfl
      calc
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
          = ∑ x : Sites .d2 L, ϕ x ^ 2 *
              singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f :=
            Finset.sum_congr rfl fun x _ => congrArg (ϕ x ^ 2 * ·) (hsing_eq x)
        _ ≤ Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
              Absorb.ZCase.weightedKinetic .d2 R ϕ f :=
            weighted_singletIn_offsets_le_2d h2l_pos hL_loop hR ϕ f uu.1 uu.2
              (fun j => by exact_mod_cast hu1_bd j) (fun j => by exact_mod_cast hu2_bd j) hu1 hu2 hne
    refine hstep1.trans ?_
    have hk_nn := Outside.weightedKinetic_nonneg R ϕ f
    have hlc_pos := Loops.loopConst_pos 2
    calc
      (∑ uu ∈ pairs, ∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
        ≤ ∑ _uu ∈ pairs, (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
          Finset.sum_le_sum hper_uu
      _ = (pairs.card : ℝ) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.ZCase.weightedKinetic .d2 R ϕ f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (625 * (l : ℝ) ^ 4) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 * (1 / R ^ 2) *
            Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
          mul_le_mul_of_nonneg_right hpairs_card
            (mul_nonneg (mul_nonneg (mul_nonneg hlc_pos.le (sq_nonneg _)) (by positivity)) hk_nn)
      _ = partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
          unfold partLossConst; push_cast; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine hsum_int.trans ?_
  calc
    (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        (∑ x : Sites .d2 L, ϕ x ^ 2 * ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0)
      ≤ (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          (partLossConst * (l : ℝ) ^ 6 * (1 / R ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ f) :=
        mul_le_mul_of_nonneg_left hsum_all
          (div_nonneg zero_le_one (mul_nonneg (sq_nonneg τ) (pow_nonneg hl0.le 4)))
    _ = (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
        field_simp [hτ.ne', hl0.ne', hR.ne']

/-- Uniformly `PartDraw`-averaged weighted no-reading trace loss (zero Lipschitz / occupation error). -/
theorem partSingleMean2D_weighted_traceLoss_le {q p l M : ℕ} [NeZero p]
    (D : Grid .d2 L q) {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : CWave .d2 L}
    (hf : D.complexAllowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    let Z := Outside.nonVoidZone .d2 L q u
    partSingleMean2DC p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace
        (partNoReadRegion τ P Z ω)ᶜ) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
  intro Z
  unfold partSingleMean2DC
  exact ((uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ =>
    part_weighted_traceLoss_le D hf hp h2l hL_big hτ hR P ϕ hϕ).trans
    (le_of_eq ((uniformLaw (PartDraw .d2 L p l)).mean_const _))

end WeightedTraceLoss2D


end SquareTJ.PlanarZ
