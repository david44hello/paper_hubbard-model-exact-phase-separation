-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExtendScale
public import ExactHubbard.MeanShell
public import ExactHubbard.RawDouble
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t ξ : ℝ} {P : Setup d ν} {W : Plan P U}

lemma Scale.divisible (T : Scale W t) (hν : 0 < ν) (hν' : ν < 1/2)
    (hξ : ξ ∈ Set.Ioc (0:ℝ) 1) (ht : Ready P ξ t) {ε : ℝ} (hε : 5*ξ ≤ ε/4) :
    T.Divisible ε := by
  obtain ⟨η,hη,hreal⟩ := T.physical_near
  refine ⟨η,hη.1,?_⟩
  filter_upwards [hreal,T.all_events ht.2.2.2,W.control,eventually_ge_atTop (4*T.Q)]
    with L hnear hevents hc hL
  intro inst he hd h hh hρ ψ hmem hn hψ
  obtain ⟨hrot,hmin⟩ := hnear he h hh hρ ψ hmem hn hψ
  have hev := hevents he hd _ _ hrot ((W.Y L).norm_map _ |>.trans hn) hmin
  have hD := raw_double W.pos W.hR ((by decide : 3 ≤ 4).trans he.1) hh hn
    (hψ.trans (add_le_add_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hη.2) _))
  have ha := mean_shell hh hmem hn T.center (Faces.profile (d := d) W.q T.Q) T.area_nonneg
    (Faces.difference (d := d) W.hq (T.base_small ht) hL T.qdiv hd)
  have hb := ha.trans (T.boundary_error hν hξ.1 ht hρ.2 hD)
  exact (T.to_sharp hν hν' hξ ht hL hd (hc he) hn hev hb).trans
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

theorem spatial (hl : CutoffLeaf d) : SpatialLaw d := by
  intro ν hν hν'
  obtain ⟨P,hplan⟩ := select hl hν
  obtain ⟨U₀,hU⟩ := eventually_atTop.mp (hplan.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨U₀,(hU U₀ le_rfl).2,?_⟩
  intro ε he
  let ξ := min 1 (ε/20)
  have hξ : ξ ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (by positivity),min_le_left _ _⟩
  have he' : 5*ξ ≤ ε/4 := by linarith only [show ξ ≤ ε/20 from min_le_right _ _]
  obtain ⟨t₀,hT⟩ := eventually_atTop.mp
    ((ready P hν hξ.1).and ((available P).and (eventually_gt_atTop (0:ℝ))))
  refine ⟨t₀,(hT _ le_rfl).2.2,?_⟩
  intro U hu t ht
  obtain ⟨W⟩ := (hU U hu).1
  obtain ⟨T⟩ := (hT t ht).2.1 U W
  exact T.extend he (T.divisible hν hν' hξ (hT t ht).1 he')

end ExactHubbard.Space

namespace ExactHubbard

theorem spatial_of_leaf (hl : cutoff_8_1) : theorem_1_3 :=
  fun d => Space.spatial (hl d)

/-- The four conclusions have one remaining input, the leaf inequality
for the product cutoffs in the paper. -/
theorem section_one_of_leaf (hl : cutoff_8_1) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 := by
  obtain ⟨h₁,h₂,h₄⟩ := energy_of_leaf hl
  exact ⟨h₁,h₂,spatial_of_leaf hl,h₄⟩

end ExactHubbard
