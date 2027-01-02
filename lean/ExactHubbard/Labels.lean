-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import WeakExchange.PlanIsoperim
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical

/-- The index i starts at zero for level one. The integer side of an
i-block is q times mult i, with q the base side in lattice sites. -/
structure Layout (d : Dim) (L : ℕ) [NeZero L] where
  q : ℕ
  k : ℕ
  M : ℕ
  mult : ℕ → ℕ
  base : mult 0 = 1
  nested : ∀ i, mult i ∣ mult (i+1)
  positive : ∀ i, 0 < mult i
  fits : mult k * q ∣ L
  grid : Grid d L q
  order : ℕ × V d L → ℕ
  ordered : Function.Injective order

inductive Mark where
  | none | full | low | neither | thin | high | negative
  deriving DecidableEq

instance : Fintype Mark where
  elems := {.none, .full, .low, .neither, .thin, .high, .negative}
  complete := by intro x; cases x <;> simp

namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def sideAt (i : ℕ) := G.mult i * G.q
def scale (U : ℝ) (i : ℕ) := (G.sideAt i : ℝ) / polaronR d U
def baseSet (i : ℕ) (a : V d L) := gridBox d L G.q (G.mult i) a
def centers (i : ℕ) := corners d L (G.sideAt i)
def front (i : ℕ) (a : V d L) :=
  (G.centers i).filter fun z => torusMaxDist z a ≤ G.sideAt i
def triple (i : ℕ) (a : V d L) := (G.front i a).biUnion (G.baseSet i)
def χsq (i : ℕ) (a x : V d L) := ∑ z ∈ G.baseSet i a, G.grid.χ z x ^ 2
def support (i : ℕ) (a : V d L) := Finset.univ.filter fun x => G.χsq i a x ≠ 0

def u (U : ℝ) (X : Occupation d L) (i : ℕ) (a : V d L) : ℝ :=
  (∑ x : V d L, G.χsq i a x * missing (d := d) {x} X) /
    (rhoStarConst d * G.scale U i ^ d.toNat)

abbrev Record := Fin (G.k + 1) → V d L → Mark

def tag (s : G.Record) (i : ℕ) (a : V d L) : Mark :=
  if hi : i ≤ G.k then s ⟨i, Nat.lt_succ_of_le hi⟩ a else .none

def expanded (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  0 < i ∧ ∃ y ∈ G.centers (i-1), y ∈ cube (G.sideAt i) a ∧ G.tag s (i-1) y ≠ .none

def deep (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  0 < i ∧ (G.tag s i a = .full ∨ G.tag s i a = .low) ∧ ¬ G.expanded s i a ∧
    ∀ y ∈ G.front i a, G.tag s i y ≠ .none → G.tag s i y = G.tag s i a

/-- The coarse kind is inherited from the unexpanded ancestor. -/
def inherits (s : G.Record) (x : V d L) (m : Mark) : Prop :=
  ∃ i ≤ G.k, ∃ a ∈ G.centers i, x ∈ G.baseSet i a ∧
    ¬ G.expanded s i a ∧ G.tag s i a = m

/-- In the earlier grid alphabet, full denotes F, void denotes L and
low denotes M. Only the last class pays the mixed-cube charge. -/
def kind (s : G.Record) (x : V d L) : Kind :=
  if G.inherits s x .full then .full else if G.inherits s x .low then .void else .low

def pay (U : ℝ) (s : G.Record) (X : Occupation d L) (A : SetOfSites d L) : ℝ :=
  (∑ x ∈ A, if G.kind s x = .low then 1 + |G.u U X 0 x| else 0) +
    (∑ x ∈ A, ∑ y ∈ A, if G.kind s x = .full ∧ G.kind s y = .void ∧
      torusMaxDist x y ≤ G.q then (1:ℝ) else 0)

def contour (s : G.Record) : SetOfSites d L :=
  (G.centers 0).filter fun x => G.kind s x = .low ∨
    ∃ y ∈ G.centers 0, torusMaxDist x y ≤ G.q ∧
      ((G.kind s x = .full ∧ G.kind s y = .void) ∨
       (G.kind s x = .void ∧ G.kind s y = .full))

def collar (s : G.Record) (r : ℕ) :=
  (G.centers 0).filter fun x => ∃ y ∈ G.contour s, torusMaxDist x y ≤ r * G.q

def active (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  i ≤ G.k ∧ 0 < i ∧ a ∈ G.centers i ∧ G.tag s i a ≠ .none ∧ ¬ G.expanded s i a

def rule2 (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  G.active s i a ∧ ¬ G.deep s i a

def rule3 (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  G.active s i a ∧ G.deep s i a ∧ ¬ Disjoint (G.baseSet i a) (G.collar s G.M)

def next (s : G.Record) (i : ℕ) (a : V d L) : Prop :=
  (G.rule2 s i a ∧ ∀ j y, G.rule2 s j y → G.order (i,a) ≤ G.order (j,y)) ∨
  ((∀ j y, ¬ G.rule2 s j y) ∧ G.rule3 s i a ∧
    ∀ j y, G.rule3 s j y → j < i ∨ j = i ∧ G.order (i,a) ≤ G.order (j,y))

def admissibleMark (i : ℕ) (m : Mark) : Prop :=
  m = .full ∨ m = .low ∨
    if i = 0 then m = .thin ∨ m = .high ∨ m = .negative else m = .neither

def assign (s t : G.Record) (j : ℕ) (A : SetOfSites d L) : Prop :=
  ∀ i : Fin (G.k+1), ∀ y, if i.val = j ∧ y ∈ A then
    s i y = .none ∧ admissibleMark j (t i y) else t i y = s i y

def advance (s t : G.Record) : Prop :=
  ∃ i a, G.next s i a ∧ G.assign s t (i-1) ((G.centers (i-1)) ∩ cube (G.sideAt i) a)

/-- Whole sibling batches are assigned in one step. R2 takes priority
over R3, where the highest eligible level is chosen first. -/
def terminal (s : G.Record) : Prop :=
  (∃ t, G.assign (fun _ _ => .none) t G.k (G.centers G.k) ∧
    Relation.ReflTransGen G.advance t s) ∧ ∀ i a, ¬ G.next s i a

def leaves := Finset.univ.filter G.terminal

def margin (b : ℝ) (i : ℕ) := (2 - (1/2:ℝ)^i) * b
def prior (b : ℝ) (i : ℕ) := if i = 0 then b/2 else margin b (i-1)
def mid (b : ℝ) (i : ℕ) := (prior b i + margin b i)/2
def gap (b : ℝ) (i : ℕ) := (1/2:ℝ)^(i+3) * b

def Fits (b U : ℝ) (s : G.Record) (X : Occupation d L) : Prop :=
  ∀ i ≤ G.k, ∀ a ∈ G.centers i,
    let v := G.u U X i a
    match G.tag s i a with
    | .none => True
    | .full => 1 - margin b i ≤ v ∧ v ≤ 2 + margin b i
    | .low => |v| ≤ margin b i / 6
    | .neither => v ∈ Set.Icc (mid b i / 6) (1 - mid b i) ∨
        2 + mid b i ≤ v ∨ v ≤ -(mid b i / 6)
    | .thin => b/8 ≤ v ∧ v ≤ 1 - 3*b/4
    | .high => 2 + 3*b/4 ≤ v
    | .negative => v ≤ -(b/8)

def Contours (b U c C : ℝ) (s : G.Record) (X : Occupation d L) : Prop :=
  (∀ i ≤ G.k, ∀ a ∈ G.centers i, G.tag s i a = .neither ∨ G.tag s i a = .thin ∨
     G.tag s i a = .high ∨ G.tag s i a = .negative →
     c * gap b i * G.scale U i ^ (d.toNat-1) ≤
       G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.baseSet i a)) ∧
  (∀ i ≤ G.k, ∀ a ∈ G.centers i, G.expanded s i a → 1 ≤ G.pay U s X (G.triple i a)) ∧
  ∀ r : ℕ, 1 ≤ r → ((G.collar s r).card:ℝ) ≤ C * (r:ℝ)^d.toNat * G.pay U s X (G.centers 0)

end Layout

def ContourLaw (d : Dim) : Prop :=
  ∃ b₀ c C : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∀ U : ℝ, 4 ≤ U →
    ∀ L : ℕ, ∀ [NeZero L], Even L → ∀ G : Layout d L, 20 ≤ G.M →
    (G.k ≠ 0 → G.M+2 ≤ G.mult 1) →
    ∀ s ∈ G.leaves, ∀ X, G.Fits b U s X → G.Contours b U c C s X

end ExactHubbard
