-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpinTable
public import ExactHubbard.HoleMask
public import ExactHubbard.AdjacentPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ : ℝ} {a x : V d L} {ψ : Vec d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}
variable {T : SpinTable d L}

def Tracks (T : SpinTable d L) (P : Recorded d L n) (g : TJConf (V d L) → ℝ) : Prop :=
  ∀ u, T.avg (fun e => e.post.mean u) =
    ∑ i, ∑ η, u (holes η) * ‖(numbered P).waves g i η‖^2

/-- The original charge and the recorded positions enter at different
stages. The law of the local vacancy count is unchanged by both channels. -/
def conditioned (hu : 0 < U) (hbuf : buffer d U ≤ G.q)
    (t : Draw d G.q) (hn : ‖ψ‖ = 1)
    (hP : (G.cleared s t hu (Pure (d := d) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (hT : Tracks T P g)
    (ha : a ∈ G.centers 0) (hc : G.closeToEdge s .void 1 a) :
    G.ConditionedCount U a ψ T.ν
      (fun i => cubeOcc (T.row i).raw G.grid (polaronR d U) a) where
  post i := (T.row i).post
  count i := by
    refine ((T.row i).count G.grid (polaronR d U) a).trans ?_
    refine congrArg (T.row i).post.mean (funext fun Y => ?_)
    rw [relativeCount,G.scale_base]
  preserved w := by
    let k := fun Y => w (G.relativeCount U a Y)
    refine (hT k).trans ((register_preserves hP hg k).trans ?_)
    unfold cleared
    rw [strip_preserves _ _ k (fun X Y h => congrArg w (G.unchanged_count hu hbuf t ha hc X Y h))]
    change (∑ _ : Fin 1, expect (holeMask k) ψ) = _
    rw [Fin.sum_univ_one,holeMask_mean]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma full_close (ha : a ∈ G.centers 0) (hk : G.kind s a = .full) :
    G.closeToEdge s .void 1 a := by
  rw [G.centers_zero] at ha
  exact withinDist_mono (by decide : 0 ≤ 1)
    ((withinDist_zero_iff ha).mpr (by rw [G.rich_phase,hk]; simp))

lemma surface_full (hr : 10 ≤ r) (hM : r+10 ≤ G.M)
    (ha : a ∈ surfaceCubes d G.q (G.dense s r))
    (hx : x ∈ Outside.enlargedCorners d L G.q 1 a) :
    x ∈ G.collar s G.M ∧ G.kind s x = .full := by
  obtain ⟨hh,hn⟩ := surfaceCubes_outerRegion_dist G.grid.positive G.grid.divides
    (G.phase s .full) (by omega : 3 ≤ r) ha
  obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
  have hc : x ∈ G.centers 0 := by rwa [G.centers_zero]
  have hk := G.core_kind hc (not_withinDist_step (r := 0) (k := 1) hd
    (fun h => hn (withinDist_mono (by omega) h)))
  have hv := withinDist_step (by rwa [torusMaxDist_comm] : torusMaxDist a x ≤ 1*G.q) hh
  exact ⟨(Finset.mem_filter.mp (G.in_band hc hk (withinDist_mono (by omega : r+3+1 ≤ G.M) hv))).1,hk⟩

end ExactHubbard.Layout
