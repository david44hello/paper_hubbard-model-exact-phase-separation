-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DenseEdge
public import ExactHubbard.WeightedRead
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {I B : Region d L}
  {U : ℝ} {g : TJConf (V d L) → ℝ}

/-- A base cube can be omitted from the exchange estimate only if
its entire enlarged neighborhood lies in the cleared region. -/
def activeKinds (B : Region d L) (z : Sites d L) : Kind :=
  if enlarged d L G.q z ⊆ B then .void else .unread

lemma covers_active (B : Region d L) :
    Bᶜ ⊆ Outside.nonVoidZone d L G.q (G.activeKinds B) := by
  intro x hx
  have hz : G.foot x ∈ corners d L G.q := cornerOf_mem_corners _ x
  have he : x ∈ enlarged d L G.q (G.foot x) :=
    Outside.cube_subset_enlarged hz (mem_cube_cornerOf G.grid.divides x)
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hz,?_⟩,he⟩
  have hn : ¬ enlarged d L G.q (G.foot x) ⊆ B := fun hs => Finset.mem_compl.mp hx (hs he)
  rw [activeKinds,ite_eq_right hn]
  decide

lemma enlarged_foot {x z : Sites d L} (hx : x ∈ enlarged d L G.q z) :
    torusMaxDist (G.foot x) z ≤ G.q := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  rw [foot,(cornerOf_eq_iff G.grid.divides x (Finset.mem_filter.mp ha).1).mpr hx]
  exact (Finset.mem_filter.mp ha).2

lemma enlarged_step {x z : Sites d L} (hx : x ∈ enlarged d L G.q z) :
    torusMaxDist x z ≤ 2*G.q := by
  have hf := Whitney.torusMaxDist_lt_of_mem_cube G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) (mem_cube_cornerOf G.grid.divides x)
    (Whitney.self_mem_cube G.grid.positive (G.foot x))
  refine (Whitney.torusMaxDist_triangle x (G.foot x) z).trans ?_
  change torusMaxDist x (G.foot x) < G.q at hf
  have := G.enlarged_foot hx
  omega

lemma active_collar (hi : G.NearDense s r I) (hr : 10 ≤ r) (t : Draw d G.q)
    {z : Sites d L} (hz : z ∈ Outside.nonVoidCubes d L G.q (G.activeKinds (G.lowSide s t)))
    (he : (enlarged d L G.q z ∩ Iᶜ).Nonempty) : z ∈ G.collar s (r+3) := by
  have hn : ¬ enlarged d L G.q z ⊆ G.lowSide s t := by
    intro h
    exact (Finset.mem_filter.mp hz).2 (ite_eq_left h)
  obtain ⟨x,hx'⟩ := he
  obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx'
  obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp hn
  have hgap : ∃ a ∈ enlarged d L G.q z, a ∈ (I ∪ G.lowSide s t)ᶜ := by
    by_cases hxa : x ∈ G.lowSide s t
    · have hny : y ∉ I := by
        intro hiy
        have he' := Whitney.torusMaxDist_triangle y z x
        rw [torusMaxDist_comm z x] at he'
        have hd : torusMaxDist y x ≤ 8*G.q := by
          have := G.enlarged_step hx
          have := G.enlarged_step hy
          omega
        have hh := G.far_from_sparse hi hr hiy hd
        have hv := G.core_kind (G.foot_center x)
          (G.shift_away (r := 9) (k := .void) (s := s) t hxa)
        rw [hh] at hv
        contradiction
      exact ⟨y,hy,by simp [hny,hya]⟩
    exact ⟨x,hx,by simp [Finset.mem_compl.mp hxi,hxa]⟩
  obtain ⟨a,ha,h⟩ := hgap
  apply G.collar_step (t := 1) (by rw [G.centers_zero]; exact (Finset.mem_filter.mp hz).1)
    (G.complement_collar hi hr t h) _ (by omega)
  rw [one_mul,torusMaxDist_comm]
  exact G.enlarged_foot ha

lemma region_collar {π : Law (Region d L)} (hr : 10 ≤ r) (t : Draw d G.q)
    (hi : ∀ I, 0 < π.weight I → G.NearDense s r I) :
    Outside.extNonVoidCubes d L G.q π (G.activeKinds (G.lowSide s t)) ⊆
      G.collar s (r+3) := by
  intro z hz
  obtain ⟨hz,I,hI,he⟩ := Finset.mem_filter.mp hz
  exact G.active_collar (hi I hI) hr t hz he

lemma cleared_empty (hu : 0 < U) (s : G.Record) (t : Draw d G.q)
    (f : Ensemble d L) (x : V d L) (hx : x ∈ G.lowSide s t) :
    (G.cleared s t hu f).avg (emptyOp x) = 0 := by
  have he : x ∈ around (d := d) (G.lowSide s t) ⌈polaronR d U⌉₊ :=
    (around_iff _ _).mpr ⟨x,hx,by rw [Whitney.torusMaxDist_self]; omega⟩
  rw [cleared,Strip.empty_eq,pad_value _ hu he,Real.cos_pi_div_two]
  ring

theorem no_holes {f : Ensemble d L} {P : Recorded d L n}
    (hp : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hx : ∀ x ∈ B, f.avg (emptyOp x) = 0) {η : TJConf (V d L)}
    (hη : projectedFamily (numbered P) g η ≠ 0) :
    ∀ x ∈ holes η, x ∉ B := by
  intro x h hole
  have he : η x = none := by simpa [holes] using h
  apply hη
  ext i
  have hr := site_weight_zero hp hg (hx x hole) i
  have hle : ‖(numbered P).waves g i η‖^2 ≤ Exclusion.siteWt ((numbered P).waves g i) x := by
    have h₀ := Finset.single_le_sum
      (f := fun ζ : TJConf (V d L) => if ζ x = none then ‖(numbered P).waves g i ζ‖^2 else 0)
      (fun ζ _ => by split <;> positivity) (Finset.mem_univ η)
    rwa [ite_eq_left he] at h₀
  rw [hr] at hle
  change (numbered P).waves g i η = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((numbered P).waves g i η)])

theorem active_fits {f : Ensemble d L} {P : Recorded d L n}
    (hp : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hx : ∀ x ∈ B, f.avg (emptyOp x) = 0) {J b : ℝ} (hb : 0 < b) :
    ∀ η, projectedFamily (numbered P) g η ≠ 0 →
    ∀ z ∈ corners d L G.q, G.grid.fits J b (G.activeKinds B z) z (holes η) := by
  intro η hη z hz
  by_cases h : enlarged d L G.q z ⊆ B
  · have hzero : blockCount (G.grid.χ z) (holes η) = 0 := by
      refine Finset.sum_eq_zero fun x hx' => ?_
      have hh : G.grid.χ z x = 0 := by
        by_contra hh
        apply no_holes hp hg hx hη x hx'
        apply h
        refine Finset.mem_biUnion.mpr ⟨G.foot x,Finset.mem_filter.mpr
          ⟨cornerOf_mem_corners _ _,?_⟩,mem_cube_cornerOf G.grid.divides x⟩
        rw [torusMaxDist_comm]
        exact G.chi_step (by rwa [G.centers_zero]) hh
      rw [hh]; norm_num
    rw [activeKinds,ite_eq_left h]
    simp only [WeakExchange.Grid.fits,WeakExchange.Grid.occ,hzero,zero_div]
    constructor <;> positivity
  rw [activeKinds,ite_eq_right h]
  trivial

end ExactHubbard.Layout
