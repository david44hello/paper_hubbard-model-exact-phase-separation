-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicMeshes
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

/-- A sample retains the full measured pair, the sites of small exchange
before the mask, and the conditional distribution of vacancy positions. -/
structure SpinRow (d : Dim) (L : ℕ) [NeZero L] where
  raw : WeakExchange.Pair d L
  low : Region d L
  post : Law (Region d L)
  full : raw.Ω = Finset.univ
  count : ∀ {q : ℕ} (D : WeakExchange.Grid d L q) (R : ℝ) (a : Sites d L),
    cubeOcc raw D R a =
      post.mean (fun Y => blockCount (D.χ a) Y / (rhoStarConst d * ((q:ℝ)/R)^d.toNat))

namespace SpinRow
variable (e : SpinRow d L)
def cut (Z : Region d L) := e.raw.restrictSupport (e.low ∩ Z)
def loss (Z Y : Region d L) := e.raw.localTrace (Y \ (e.low ∩ Z))
def bad (K : Cells d L R w) (η : ℝ) (Y : Region d L) := K.rawBadCharge (2*η) e.raw e.low Y
def empty (K : Cells d L R w) (η : ℝ) (Y : Region d L) := K.rawEmptyVolume (2*η) e.raw e.low Y
def bill (W : Window) (q : ℕ) (R μ δ : ℝ) (Z A I : Region d L) :=
  reducedPrice W R μ δ Iᶜ (psiHot q A) (psiHot_mem_Icc q A) (e.cut Z)
end SpinRow

structure SpinTable (d : Dim) (L : ℕ) [NeZero L] where
  n : ℕ
  ν : Law (Fin n)
  row : Fin n → SpinRow d L

namespace SpinTable
def avg (T : SpinTable d L) (F : SpinRow d L → ℝ) := T.ν.mean fun i => F (T.row i)

def combine (π : Law α) (T : α → SpinTable d L) : SpinTable d L :=
  let A := Σ j, Fin (T j).n
  let e := (Fintype.equivFin A).symm
  let w (x : A) := π.weight x.1 * (T x.1).ν.weight x.2
  ⟨_,⟨fun i => w (e i),fun i => mul_nonneg (π.nonnegative _) (Law.nonnegative ..),by
    rw [e.sum_comp w]
    simp only [A,Fintype.sum_sigma,w,← Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ => (congrArg (π.weight j * ·) (T j).ν.total).trans
      (mul_one _)).trans π.total⟩,
    fun i => (T (e i).1).row (e i).2⟩

lemma avg_combine (π : Law α) (T : α → SpinTable d L) (F : SpinRow d L → ℝ) :
    (combine π T).avg F = π.mean (fun j => (T j).avg F) := by
  let A := Σ j, Fin (T j).n
  let e := (Fintype.equivFin A).symm
  refine (e.sum_comp (fun i : A =>
    π.weight i.1 * (T i.1).ν.weight i.2 * F ((T i.1).row i.2))).trans ?_
  simp only [A,Fintype.sum_sigma,avg,Law.mean,Finset.mul_sum,mul_assoc]

lemma avg_const (T : SpinTable d L) (a : ℝ) : T.avg (fun _ => a) = a :=
  T.ν.mean_const _

lemma avg_switch (T : SpinTable d L) (π : Law α) (F : α → SpinRow d L → ℝ) :
    π.mean (fun j => T.avg (F j)) = T.avg (fun e => π.mean fun j => F j e) := by
  simp only [avg,Law.mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
end SpinTable

namespace FamilySample
variable [Mesh] (X : FamilySample l τ Z f)

def table : SpinTable d L where
  n := X.n
  ν := X.ν
  row i :=
    ⟨X.raw i,Reading.lowExchangeRegion (parts d L l (X.v i)) (X.s i),
      X.law i,rfl,fun D R a => X.raw_occ D R a i⟩

lemma table_empty {Z : Region .d3 L} {f : ι → CWave .d3 L} (X : FamilySample l τ Z f)
    (K : Cells .d3 L R w) (η : ℝ) (Y : Region .d3 L) :
    X.table.avg (fun e => e.empty K η Y) = X.avg (observedEmpty l K τ η f Y) := by
  simp only [avg,SpinTable.avg,table,SpinRow.empty,observedEmpty,lowExchangeRegion,Finset.inter_univ]
  rfl

lemma table_bad {Z : Region .d3 L} {f : ι → CWave .d3 L} (X : FamilySample l τ Z f)
    (K : Cells .d3 L R w) (η : ℝ) (Y : Region .d3 L) :
    X.table.avg (fun e => e.bad K η Y) = X.avg (observedBad l K τ η f Y) := by
  simp only [avg,SpinTable.avg,table,SpinRow.bad,observedBad,lowExchangeRegion,Finset.inter_univ]
  rfl
end FamilySample

end ExactHubbard.Coherent
