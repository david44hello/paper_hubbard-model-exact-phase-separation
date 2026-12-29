-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EmptyTransport
public import ExactHubbard.SuppliedRegions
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

open WeakExchange.Geometry CellSurface GlueAverage WeakExchange.Flex
open Marginal Marginal.RefCells
variable {L m q n l : ℕ} [NeZero L] {R w τ η : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

set_option maxHeartbeats 1400000 in
/-- On the aligned torus the two translated mixed-state fractions
are identical at every coarse corner. -/
theorem translated_origin [NeZero m] (ht : IsEvenTorusSize L)
    (r : Recorded .d3 L n) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hτ : 0 < τ) (hp : CellParams L m l) (hl : 2*l ≤ L)
    (hq : 2 ≤ q) (O : Region .d3 L)
    {z : Sites .d3 L} (hz : z ∈ corners .d3 L q) (e : Bool) :
    translatedStat hp hl hq K O hτ η g hu r z e =
      Cubic.meanRef hp hl hq O K hτ η g u r e := by
  rw [← translatedStat_zero hp hl hq K O hτ η g hu,translatedStat_eq,translatedStat_eq]
  let hv := validCellParams_iff_cellParams.mpr hp
  let G := ensemble g hu (numbered r)
  have hr : z ∈ corners .d3 L K.k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      hk.trans ((Finset.mem_filter.mp hz).2 i)⟩
  have h0 : (0 : Sites .d3 L) ∈ corners .d3 L q := by simp [corners]
  have he := Defect.move_enlarged D hL hz h0
  rw [sub_zero] at he
  have hv' : vol .d3 R (enlarged .d3 L q z) = vol .d3 R (enlarged .d3 L q 0) := by
    rw [he,vol,vol,Defect.move,Finset.card_map]
  have hcov (t : Sites .d3 L) (i) :
      WaveMove z (coord (G (t+z)) i) (coord (G t) i) := by
    let h := (numbered_sectors r g i).choose
    have hsec : ∀ ξ, (holes ξ).card ≠ h →
        LocalGauge.gauged g ((numbered r).ψ i) ξ = 0 := (numbered_sectors r g i).choose_spec
    exact Classical.choice (motion_covariant ht hsec hg hu t z)
  cases e
  · change badFraction hv hτ q K η G z = badFraction hv hτ q K η G 0
    unfold badFraction RefCells.fraction
    refine Eq.trans ?_ (Defect.mean_perm (Equiv.addRight z) _)
    refine congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun t => ?_)
    dsimp only [Equiv.coe_addRight]
    rw [hv',mesh_beta,mesh_beta,he]
    refine congrArg (fun x : ℝ => x / (Fintype.card (PartSample Dim.d3.toNat L m l):ℝ) / vol .d3 R (enlarged .d3 L q 0)) (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := jitterMesh hv ω
    exact (mix_bad_move (hcov t) hK hr l τ η _).symm
  · change emptyFraction hv hτ q K η G z = emptyFraction hv hτ q K η G 0
    unfold emptyFraction RefCells.fraction
    refine Eq.trans ?_ (Defect.mean_perm (Equiv.addRight z) _)
    refine congrArg (Outside.unifSiteLaw .d3 L).mean (funext fun t => ?_)
    dsimp only [Equiv.coe_addRight]
    rw [hv',mesh_empty _ _ hR,mesh_empty _ _ hR,he]
    refine congrArg (fun x : ℝ => x / (Fintype.card (PartSample Dim.d3.toNat L m l):ℝ) / vol .d3 R (enlarged .d3 L q 0)) (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := jitterMesh hv ω
    exact (mix_empty_move (hcov t) hK hr l τ η _).symm

end ExactHubbard.Coherent
