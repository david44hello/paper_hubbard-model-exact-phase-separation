-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LeafFits
public import ExactHubbard.MassEquality
public import ExactHubbard.Spin
import ExactHubbard.LocalMotion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c v w : ℝ}

/-- The deterministic refinement of the neither outcome at level zero. -/
def fineLabel (v : ℝ) : Mark :=
  if v < 0 then .negative else if v < 3/2 then .thin else .high

/-- The first cosine branch selects negative. On its sine branch the
second cosine and sine branches select thin and high respectively. -/
def fineAngleFor (second : Bool) (m : Mark) : ℝ :=
  if second then
    if m = .high then Real.pi/2 else 0
  else
    if m = .negative then 0 else Real.pi/2

/-- Both angles are defined on the whole real line, including the
gaps between the three possible windows of the neither outcome. -/
def fineAngle (second : Bool) (v : ℝ) : ℝ :=
  fineAngleFor second (fineLabel v)

lemma fineLabel_cases (v : ℝ) :
    fineLabel v = .thin ∨ fineLabel v = .high ∨ fineLabel v = .negative := by
  unfold fineLabel
  split_ifs <;> simp

lemma fineLabel_admissible (v : ℝ) : admissibleMark 0 (fineLabel v) := by
  exact Or.inr (Or.inr (by simpa using fineLabel_cases v))

lemma fineAngle_values (second : Bool) (v : ℝ) :
    fineAngle second v = 0 ∨ fineAngle second v = Real.pi/2 := by
  unfold fineAngle fineAngleFor
  split_ifs <;> simp

lemma fineAngle_range (second : Bool) (v : ℝ) :
    fineAngle second v ∈ Set.Icc 0 (Real.pi/2) := by
  have hp : 0 ≤ Real.pi/2 := by positivity
  rcases fineAngle_values second v with h|h
  · rw [h]
    exact ⟨le_rfl,hp⟩
  · rw [h]
    exact ⟨hp,le_rfl⟩

lemma readWeight_neither (U b c : ℝ) (i : ℕ) (v : ℝ) :
    G.readWeight U b c i .neither v =
      Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v) :=
  rfl

/-- The selected fine label receives the entire neither amplitude. -/
lemma readWeight_fine (U b c : ℝ) (i : ℕ) (v : ℝ) {m : Mark}
    (hm : m = .thin ∨ m = .high ∨ m = .negative) :
    G.readWeight U b c i m v =
      if fineLabel v = m then G.readWeight U b c i .neither v else 0 := by
  rcases lt_or_ge v 0 with hn|hn
  · have ht : v < 3/2 := by linarith
    rcases hm with rfl|rfl|rfl <;>
      simp [readWeight,fineLabel,hn,hn.not_ge,ht.not_ge]
  rcases lt_or_ge v (3/2) with ht|ht
  · rcases hm with rfl|rfl|rfl <;>
      simp [readWeight,fineLabel,hn,hn.not_gt,ht,ht.not_ge]
  · rcases hm with rfl|rfl|rfl <;>
      simp [readWeight,fineLabel,hn,hn.not_gt,ht,ht.not_gt]

lemma readWeight_fineLabel (U b c : ℝ) (i : ℕ) (v : ℝ) :
    G.readWeight U b c i (fineLabel v) v = G.readWeight U b c i .neither v := by
  rw [G.readWeight_fine U b c i v (fineLabel_cases v),ite_eq_left rfl]

/-- Products are written in the order used by `LabelTree.leaves`. -/
lemma readWeight_negative (U b c : ℝ) (i : ℕ) (v : ℝ) :
    G.readWeight U b c i .negative v =
      Real.cos (fineAngle false v) *
        (Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v)) := by
  rw [G.readWeight_fine U b c i v (m := .negative) (Or.inr (Or.inr rfl)),
    G.readWeight_neither]
  rcases fineLabel_cases v with h|h|h <;>
    simp [fineAngle,fineAngleFor,h,Real.cos_pi_div_two]

lemma readWeight_thin (U b c : ℝ) (i : ℕ) (v : ℝ) :
    G.readWeight U b c i .thin v =
      Real.cos (fineAngle true v) *
        (Real.sin (fineAngle false v) *
          (Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v))) := by
  rw [G.readWeight_fine U b c i v (m := .thin) (Or.inl rfl),
    G.readWeight_neither]
  rcases fineLabel_cases v with h|h|h <;>
    simp [fineAngle,fineAngleFor,h,Real.cos_pi_div_two,Real.sin_pi_div_two]

lemma readWeight_high (U b c : ℝ) (i : ℕ) (v : ℝ) :
    G.readWeight U b c i .high v =
      Real.sin (fineAngle true v) *
        (Real.sin (fineAngle false v) *
          (Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v))) := by
  rw [G.readWeight_fine U b c i v (m := .high) (Or.inr (Or.inl rfl)),
    G.readWeight_neither]
  rcases fineLabel_cases v with h|h|h <;>
    simp [fineAngle,fineAngleFor,h,Real.sin_pi_div_two]

/-- The three closed intervals in Section 4. -/
def fineInterval (b : ℝ) : Mark → Set ℝ
  | .thin => Set.Icc (b/8) (1-3*b/4)
  | .high => Set.Ici (2+3*b/4)
  | .negative => Set.Iic (-(b/8))
  | _ => ∅

lemma mid_zero (b : ℝ) : mid b 0 = 3*b/4 := by
  norm_num [mid,prior,margin]
  ring

lemma neither_range_zero (hb : 0 < b)
    (hv : G.readWeight U b c 0 .neither v ≠ 0) :
    v ∈ fineInterval b .thin ∨ v ∈ fineInterval b .high ∨
      v ∈ fineInterval b .negative := by
  rw [G.readWeight_neither] at hv
  have h := G.neither_range hb hv
  rw [mid_zero,show 3*b/4/6 = b/8 by ring] at h
  exact h

/-- Every point of the open b/10 neighborhood of a fine interval
has the label of that interval. Positivity of b suffices. -/
lemma fineLabel_near (hb : 0 < b) {m : Mark} (hv : v ∈ fineInterval b m)
    (hvw : |v-w| < b/10) : fineLabel w = m := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hvw
  cases m <;> simp [fineInterval] at hv
  · have h₀ : 0 ≤ w := by linarith only [hb,hv.1,hr]
    have h₁ : w < 3/2 := by linarith only [hb,hv.2,hl]
    simp [fineLabel,h₀.not_gt,h₁]
  · have h₁ : 3/2 ≤ w := by linarith only [hb,hv,hr]
    have h₀ : 0 ≤ w := by linarith only [h₁]
    simp [fineLabel,h₀.not_gt,h₁.not_gt]
  · have h₀ : w < 0 := by linarith only [hb,hv,hl]
    simp [fineLabel,h₀]

/-- Both globally extended angles are constant on the entire open
b/10 neighborhood of each of the three fine intervals. -/
lemma fineAngle_near (hb : 0 < b) {m : Mark} (hv : v ∈ fineInterval b m)
    (hvw : |v-w| < b/10) (second : Bool) :
    fineAngle second w = fineAngleFor second m := by
  rw [fineAngle,fineLabel_near hb hv hvw]

lemma fineAngle_eqOn (hb : 0 < b) (m : Mark) (second : Bool) :
    Set.EqOn (fineAngle second) (fun _ => fineAngleFor second m)
      {w | ∃ v ∈ fineInterval b m, |v-w| < b/10} := by
  rintro w ⟨v,hv,hvw⟩
  exact fineAngle_near hb hv hvw second

lemma fineInterval_of_neither (hb : 0 < b)
    (hv : G.readWeight U b c 0 .neither v ≠ 0) :
    v ∈ fineInterval b (fineLabel v) := by
  have hz : |v-v| < b/10 := by
    rw [sub_self,abs_zero]
    positivity
  rcases G.neither_range_zero hb hv with h|h|h <;>
    rw [fineLabel_near hb h hz] <;> exact h

/-- Only the initial point needs to lie in the support of neither. -/
lemma fineLabel_eq (hb : 0 < b)
    (hv : G.readWeight U b c 0 .neither v ≠ 0)
    (hvw : |v-w| < b/10) : fineLabel v = fineLabel w :=
  (fineLabel_near hb (G.fineInterval_of_neither hb hv) hvw).symm

/-- Two nearby points in the support of neither have the same
fine label and the same nonzero fine branches. -/
theorem same_fine_label (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hv : G.readWeight U b c 0 .neither v ≠ 0)
    (hw : G.readWeight U b c 0 .neither w ≠ 0)
    (hvw : |v-w| < b/10) :
    fineLabel v = fineLabel w ∧
      ∀ m : Mark, m = .thin ∨ m = .high ∨ m = .negative →
        (G.readWeight U b c 0 m v ≠ 0 ↔ G.readWeight U b c 0 m w ≠ 0) := by
  have he := G.fineLabel_eq hb.1 hv hvw
  refine ⟨he,?_⟩
  intro m hm
  rw [G.readWeight_fine U b c 0 v hm,G.readWeight_fine U b c 0 w hm,he]
  by_cases h : fineLabel w = m <;> simp [h,hv,hw]

lemma fineAngle_eq (hb : 0 < b)
    (hv : G.readWeight U b c 0 .neither v ≠ 0)
    (hvw : |v-w| < b/10) (second : Bool) :
    fineAngle second v = fineAngle second w :=
  congrArg (fineAngleFor second) (G.fineLabel_eq hb hv hvw)

lemma fineAngle_osc_zero (hb : 0 < b)
    (hv : G.readWeight U b c 0 .neither v ≠ 0)
    (hvw : |v-w| < b/10) (second : Bool) :
    |fineAngle second v - fineAngle second w| = 0 := by
  rw [G.fineAngle_eq hb hv hvw second,sub_self,abs_zero]

/-- The block charge depends only on the site occupation counts. -/
lemma u_numberOnly (U : ℝ) (i : ℕ) (a : V d L) :
    numberOnly (d := d) (fun X => G.u U X i a) := by
  intro X Y h
  dsimp only [u]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [missing_site_occupancy,missing_site_occupancy,h x]

/-- The two additional node angles as functions on occupations. -/
def fineMask (U : ℝ) (a : V d L) (second : Bool) (X : Occupation d L) : ℝ :=
  fineAngle second (G.u U X 0 a)

lemma fineMask_numberOnly (U : ℝ) (a : V d L) (second : Bool) :
    numberOnly (d := d) (G.fineMask U a second) :=
  fun X Y h => congrArg (fineAngle second) (G.u_numberOnly U 0 a X Y h)

lemma fineMask_eq (hb : 0 < b) {a : V d L} {X Y : Occupation d L}
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0)
    (hxy : |G.u U X 0 a - G.u U Y 0 a| < b/10) (second : Bool) :
    G.fineMask U a second X = G.fineMask U a second Y :=
  G.fineAngle_eq hb hx hxy second

/-- Every configuration compatible with X stays in the same constant
neighborhood. The two configurations in the definition of `Osc` may
each be compared directly with X. -/
theorem fineMask_osc_zero (hb : 0 < b) {a : V d L}
    {X : Occupation d L} {S : SetOfSites d L}
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0)
    (hm : ∀ Y : Occupation d L, compatible (d := d) X Y S →
      |G.u U X 0 a - G.u U Y 0 a| < b/10) (second : Bool) :
    Osc (d := d) (G.fineMask U a second) X S = 0 := by
  have he (Y : Occupation d L) (hy : compatible (d := d) X Y S) :
      G.fineMask U a second X = G.fineMask U a second Y :=
    G.fineMask_eq hb hx (hm Y hy) second
  have hX : compatible (d := d) X X S := ⟨fun _ _ => rfl,rfl⟩
  unfold Osc
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨X,X,hX,hX,by rw [sub_self,abs_zero]⟩
  · rintro r ⟨Y,Z,hY,hZ,rfl⟩
    exact le_of_eq (by rw [← he Y hY,← he Z hZ,sub_self,abs_zero])

/-- The two additional forks below the neither outcome at level zero.
The continuation at each fine label can be chosen independently. -/
def fineTree (U : ℝ) (a : V d L) (T : Mark → LabelTree (Occupation d L)) :
    LabelTree (Occupation d L) :=
  .fork (G.fineMask U a false) (T .negative)
    (.fork (G.fineMask U a true) (T .thin) (T .high))

lemma fineTree_blind (U : ℝ) (a : V d L)
    {T : Mark → LabelTree (Occupation d L)}
    (hn : Blind (d := d) (T .negative))
    (ht : Blind (d := d) (T .thin))
    (hh : Blind (d := d) (T .high)) :
    Blind (d := d) (G.fineTree U a T) := by
  refine ⟨G.fineMask_numberOnly U a false,hn,?_⟩
  exact ⟨G.fineMask_numberOnly U a true,ht,hh⟩

/-- Entering the fine subtree with the neither amplitude gives exactly
the three read weights used in the record amplitude. -/
lemma fineTree_leaves (U b c : ℝ) (a : V d L)
    (T : Mark → LabelTree (Occupation d L))
    (F : (Occupation d L → ℝ) → ℝ) (θ : Occupation d L → ℝ) :
    (G.fineTree U a T).leaves F
        (fun X => G.readWeight U b c 0 .neither (G.u U X 0 a) * θ X) =
      (T .negative).leaves F
        (fun X => G.readWeight U b c 0 .negative (G.u U X 0 a) * θ X) +
      ((T .thin).leaves F
        (fun X => G.readWeight U b c 0 .thin (G.u U X 0 a) * θ X) +
       (T .high).leaves F
        (fun X => G.readWeight U b c 0 .high (G.u U X 0 a) * θ X)) := by
  simp only [fineTree,LabelTree.leaves,fineMask,G.readWeight_negative,
    G.readWeight_thin,G.readWeight_high,G.readWeight_neither,mul_assoc]

end Layout

end ExactHubbard
