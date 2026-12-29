-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpinTable
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette Absorb
open Outside (unifSiteLaw)
open WeakExchange.Geometry Layout
variable {α : Type} [Fintype α] {q p : ℕ} {R w μ δ τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open CellSurface FixedU.Marginal

def meshLoss (hp : CellParams L p l) (τ : ℝ) (Z : Region .d3 L)
    (F : Heat.Family ι .d3 L) (Y : Region .d3 L) :=
  (meshLaw .d3 L p l).mean fun ω =>
    let _ : Mesh := jitterMesh (validCellParams_iff_cellParams.mpr hp) ω
    mixedMean l τ (unifSiteLaw .d3 L) Z (coord F) (observedLoss l τ Z (coord F) Y)

structure SpinTable.Realizes (T : SpinTable .d3 L) (G : Layout .d3 L)
    (hp : CellParams L p l) (hτ : 0 < τ) (Z : Region .d3 L)
    (F : Heat.Family ι .d3 L) (K : Cells .d3 L R w) (W : Window) (μ δ η : ℝ) : Prop where
  positions : ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2
  loss : ∀ Y, T.avg (fun e => e.loss Z Y) = meshLoss hp τ Z F Y
  bad : ∀ z, T.avg (fun e => e.bad K η (enlarged .d3 L G.q z)) =
    recordBeta (validCellParams_iff_cellParams.mpr hp) hτ G.q K η F z
  empty : ∀ z, T.avg (fun e => e.empty K η (enlarged .d3 L G.q z)) =
    recordEmpty (validCellParams_iff_cellParams.mpr hp) hτ G.q K η F z
  layer : ∀ A (π : Law (Region .d3 L)), π.mean (fun I => T.avg (fun e => e.bill W G.q R μ δ Z A I)) =
    G.meshBill hp W R μ δ τ Zᶜ F A π

set_option maxHeartbeats 350000 in
theorem spin_realization (G : Layout .d3 L) (hp : CellParams L p l)
    (hτ : 0 < τ) (hR : 0 < R) (Z : Region .d3 L)
    (F : Heat.Family ι .d3 L) (hf : nsq F = 1)
    (K : Cells .d3 L R w) (W : Window) (μ δ η : ℝ) :
    ∃ T : SpinTable .d3 L, T.Realizes G hp hτ Z F K W μ δ η := by
  let hv := validCellParams_iff_cellParams.mpr hp
  let A := PartSample Dim.d3.toNat L p l
  let m : A → Mesh := jitterMesh hv
  have h (ω : A) :
      let _ : Mesh := m ω
      ∃ X : FamilySample l τ Z (coord F), X.Complete K W G.q μ δ η := by
    let _ : Mesh := m ω
    exact family_moments l hτ Z ((sum_mass F).trans hf) K W G.q μ δ η
  let X (ω : A) := Classical.choose (h ω)
  have hX (ω : A) := Classical.choose_spec (h ω)
  let V : A → SpinTable .d3 L := fun ω =>
    let _ : Mesh := m ω
    (X ω).table
  let ρ := meshLaw .d3 L p l
  refine ⟨SpinTable.combine ρ V,?_,?_,?_,?_,?_⟩
  · intro u
    rw [SpinTable.avg_combine,← ρ.mean_const (∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2)]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hX ω).holes u)
  · intro Y
    rw [SpinTable.avg_combine]
    exact congrArg ρ.mean (funext fun ω => let _ : Mesh := m ω; (hX ω).loss Y)
  · intro z
    rw [SpinTable.avg_combine,mesh_beta]
    unfold ρ
    rw [mesh_mean]
    refine congrArg (fun y : ℝ => y / (Fintype.card A:ℝ))
      (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := m ω
    exact ((X ω).table_bad K η _).trans ((hX ω).bad _)
  · intro z
    rw [SpinTable.avg_combine,mesh_empty _ _ hR]
    unfold ρ
    rw [mesh_mean]
    refine congrArg (fun y : ℝ => y / (Fintype.card A:ℝ))
      (Finset.sum_congr rfl fun ω _ => ?_)
    let _ : Mesh := m ω
    exact ((X ω).table_empty K η _).trans ((hX ω).empty _)
  · intro B π
    let c := fun I (e : SpinRow .d3 L) => e.bill W G.q R μ δ Z B I
    rw [SpinTable.avg_switch _ π c,SpinTable.avg_combine]
    unfold meshBill
    refine congrArg ρ.mean (funext fun ω => ?_)
    rw [← SpinTable.avg_switch _ π c]
    let _ : Mesh := m ω
    refine congrArg π.mean (funext fun I => ?_)
    change (X ω).table.avg (c I) = G.layerBill W l R μ δ τ Zᶜ F B I
    unfold layerBill
    rw [compl_compl]
    exact (hX ω).layer B I

end ExactHubbard.Coherent
