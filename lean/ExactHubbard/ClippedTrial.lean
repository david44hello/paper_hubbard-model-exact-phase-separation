-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RecordedRemoval
public import WeakExchange.JointHotCutWave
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

set_option maxHeartbeats 2200000 in
/-- Electronic joining when the retained amplitude is also cut off near hot cubes. -/
theorem clipped_trial (S₀ : Region d L) (h : AllowedAt Z L U C₀ D ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (k : V d L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (hL : 4 ≤ L) (i₀ : H) (hf : Realizes f (JointHotCut.removed s R S₀ 0) col 1)
    (hf' : Realizes f' r col (prefixSign (d := d) A))
    {α : Type} [Fintype α] {Ξ : TJConf (V d L) → EuclideanSpace ℂ α}
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (JointHotCut.trial G S₀ 0) Ξ) :
    margin (d := d) U p C₀ ε k A B ≤
      f.energy Z U a₀ μ A k + chargeEdge U f A +
      (f'.energy Z U a₀ μ B 0 + chargeEdge U f' B) +
        increment d A B (polaronR d U) (reducedSlope d U μ C₀) Ξ := by
  obtain ⟨β,hβ,u,hu,hi,hx⟩ := hf
  obtain ⟨δ,hδ,v,hv,hj,hy⟩ := hf'
  have := readMeasure_sigma A τ P ι
  have := readMeasure_sigma B τ P' ι'
  let M := polaronR d U
  let m := reducedSlope d U μ C₀
  have hh (ω : ReadPair A B τ P P' ι ι') :=
    choose_sea G.hd col (split (d := d) A (u ω.1)) (split (d := d) B (v ω.2))
      (s.contraction (X := layer A B) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer A B) Finset.inter_subset_right G.hς G.divides ω.2)
      (fun z _ => JointHotCut.budget G S₀ ω z) (G.positive ω) (G.bounded ω)
      (G.subset ω) (JointHotCut.vanish G S₀ ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx) (hx ω.1) (hy ω.2) M m
  choose S hS using hh
  obtain ⟨hint,he⟩ := increment_integral hr A B M m
  dsimp only [M,m] at he
  rw [he]
  exact surface_trial h hl ha ⟨G.hd,G.separated⟩ k hk hu hv.sectors hi
    (fun y => split_carried (hj y))
    (W := fun ω => layerDefectIso
      (s.contraction (X := layer A B) Finset.inter_subset_left G.hς G.divides ω.1)
      (r.contraction (X := layer A B) Finset.inter_subset_right G.hς G.divides ω.2)
      _ _ _ (fun z _ => JointHotCut.budget G S₀ ω z))
    (w := fun ω => seaDet (seaInput (G.positive ω) (G.bounded ω)) (S ω))
    (fun _ => layerDefectIso_isometry _ _ _ _ _ _)
    (fun ω => (sea_spec _).2.2.2.1 (S ω))
    (fun ω => assigned G.hd col (G.subset ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx))
    (fun _ => assigned_support _ _ _ _ _ _ _ _)
    (whole_local G.hd hc) hL hint (ae_of_all _ hS)



def clip (R : ℝ) (S A : Region d L) (f : Ensemble d L) :=
  run (thetaS d R S A) f (lostSites d R S A).toList

omit [Fintype ι] [DecidableEq ι] in
theorem clip_records (R : ℝ) (S : Region d L) (hL : 1 < L)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hb : Bipartite (torusGraph d.toNat L)) (h : Records g f s.wave) :
    Records g (clip R S A f) (JointHotCut.removed s R S 0).wave :=
  records_removed hL hg hb h _ _ (fun _ hx => thetaS_eq_zero_of_notMem_lostSites d R S A hx)

lemma clip_edge (R : ℝ) (S A : Region d L) (f : Ensemble d L) (U : ℝ) :
    chargeEdge U (clip R S A f) A ≤ chargeEdge U f A := by
  unfold chargeEdge localDoublons
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [avg_sum,avg_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [clip,run_double _ _ _ _ (Finset.nodup_toList _)]
  apply mul_le_of_le_one_left
  · exact Finset.sum_nonneg fun i _ => doubleOp_expect_nonneg _ _
  rw [Join.factor]
  split
  · rw [sine_loss]; linarith [sq_nonneg (Real.sin (thetaS d R S A x))]
  norm_num

end ExactHubbard.Coherent
