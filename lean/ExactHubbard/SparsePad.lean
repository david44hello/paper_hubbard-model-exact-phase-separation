-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PadBonds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore
variable {L n n' r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {I : SetOfSites d L} {t : Draw d G.q} {U : ℝ} {f : Ensemble d L}

def cleared (s : G.Record) (t : Draw d G.q) (hu : 0 < U) (f : Ensemble d L) :=
  (pad (G.lowSide s t) hu).applyTo f

lemma cleared_same (hu : 0 < U) (hbuf : buffer d U ≤ G.q)
    (hi : G.NearDense s r I) (hr : 10 ≤ r) (t : Draw d G.q) (f : Ensemble d L) :
    Same I (G.cleared s t hu f) f := by
  apply pad_same
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨y,hy,hxy⟩ := (around_iff (G.lowSide s t) x (m := 2*⌈polaronR d U⌉₊)).mp hx
  have hd : torusMaxDist x y ≤ 8*G.q := by unfold buffer at hbuf; omega
  have hf := G.far_from_sparse hi hr hx' hd
  have he := G.core_kind (G.foot_center y) (G.shift_away (r := 9) (k := .void) (s := s) t hy)
  rw [hf] at he
  contradiction

lemma cleared_no_holes (hu : 0 < U) {R : Recorded d L n}
    (hh : (G.cleared s t hu f).RecordedBy R)
    {x : V d L} (hx : x ∈ thicken d (polaronR d U) (G.lowSide s t)) :
    (projectedEnsemble R).avg (emptyOp x) = 0 :=
  pad_clear_record hu hh (NearSurface.thicken_mono (Nat.le_ceil _) _ hx)

def stripFactor (d : Dim) := kappaConst d + 1 + 68*(d.toNat:ℝ)

lemma strip_factor_pos (d : Dim) : 0 < stripFactor d := by
  have := Sec1.kappaConst_pos d
  unfold stripFactor
  positivity

theorem cleared_projected (hu : 4 ≤ U) (hp : 0 < U) (hR : 1 ≤ polaronR d U)
    (hU : 128 * (548 * (d.toNat:ℝ)) ≤ U) (hl : 3 ≤ L) (hq : 2 ≤ G.q)
    {μ : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) (kappaConst d + 1))
    {R : Recorded d L n} {R' : Recorded d L n'}
    (hrec : f.RecordedBy R) (hrec' : (G.cleared s t hp f).RecordedBy R')
    (hr : 10 ≤ r) (hr' : r+5 ≤ G.M) (hi : G.NearDense s r I) (a : ℝ) :
    let Y := (I ∪ G.lowSide s t)ᶜ
    projectedEnergy R' U a μ Y ≤ projectedEnergy R U a μ Y +
      polaronR d U ^ 2 * U * f.avg (localDoublons (G.nearSites s)) / 128 +
      stripFactor d * stripCount U (G.lowSide s t) f := by
  intro Y
  have hy : Y ⊆ (G.lowSide s t)ᶜ := fun _ hx => Finset.mem_compl.mpr
    (fun h => Finset.mem_compl.mp hx (Finset.mem_union_right _ h))
  have hsub : expandTwo (d := d) Y ⊆ G.nearSites s :=
    G.sites_near (r := r+2+1) (by omega)
      (G.expanded_collar hq (fun _ => G.complement_collar hi hr t))
  have hi' := pad_incident hu hp hR hl hy hrec hrec'
  have ha := pad_atoms hp hy hrec hrec' hm a
  have hD := mul_le_mul_of_nonneg_left (D_subset f hsub)
    (by positivity : 0 ≤ 548*(d.toNat:ℝ)*polaronR d U^2)
  have hu' := mul_le_mul_of_nonneg_right hU (mul_nonneg (sq_nonneg (polaronR d U))
    (D_pos f (G.nearSites s)))
  unfold projectedEnergy stripFactor
  linarith only [hi',ha,hD,hu']

end ExactHubbard.Layout
