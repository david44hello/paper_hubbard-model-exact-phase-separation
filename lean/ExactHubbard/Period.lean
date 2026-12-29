-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Balance
public import WeakExchange.ExteriorPeriods
public import WeakExchange.GridBuild
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys

/-- The dyadic divisor of q is chosen first. Once q is fixed, a cell
width is obtained by dividing q by a suitable power of two. A unit
rounding interval suffices for every fixed geometric scale. -/
theorem cell_period (d : Dim) {ρ S w : ℝ}
    (hr : ρ ∈ Set.Ioc (0:ℝ) (1/2)) (hs : 1 ≤ S) (hw : 0 < w) (hws : w ≤ S) :
    ∀ᶠ U : ℝ in atTop, let R := polaronR d U
      ∃ q : ℕ, 0 < q ∧ CorrectPeriod R ρ q ∧ (q:ℝ)/R ∈ Set.Icc S (S+1) ∧
        ∀ L : ℕ, ∀ [NeZero L], q ∣ L →
          Nonempty (Grid d L q) ∧ ∃ K : Cells d L R w, K.k ∣ q ∧ K.offset = 0 := by
  have ht : Tendsto (polaronR d) atTop atTop := by
    have h := (size_large d).comp small_exchange
    exact h.congr fun U => by
      change polaronR d (4 / exchangeJ U) = _
      rw [show 4 / exchangeJ U = U from exchange_of_inverse U]
  filter_upwards [ht.eventually_ge_atTop (1 / ρ), ht.eventually_ge_atTop (8*(S+1)/w/ρ),
    ht.eventually_gt_atTop 0] with U hu hv hp
  have h1 : 1 ≤ ρ * polaronR d U := by
    rw [mul_comm]; exact (div_le_iff₀ hr.1).mp hu
  have h2 : 8*(S+1)/w ≤ ρ * polaronR d U := by
    rw [mul_comm ρ]; exact (div_le_iff₀ hr.1).mp hv
  obtain ⟨q,hq,hc,hx⟩ := choose_period hp hr.2 h1 hs
  refine ⟨q,hq,hc,hx,fun L _ hL => ⟨grid_nonempty_of_dvd d L q hL, ?_⟩⟩
  exact Exterior.aligned_cells d hp hw (hws.trans hx.1) hx.2 h2 hc hL

end ExactHubbard
