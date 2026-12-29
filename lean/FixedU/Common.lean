-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HopRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

abbrev Systems (d : Dim) := ∀ L : ℕ, ∀ [NeZero L], Family d L

def Common {d : Dim} (valid : ℕ → Prop) (F : Systems d) : Prop :=
  ∃ P : Series d, Shapes P ∧ ∀ L : ℕ, ∀ [NeZero L], 2 < L → valid L → Agrees P (F L)

def ClosedBrackets (d : Dim) : Prop :=
  ∀ P Q : Series d, Shapes P → Shapes Q →
    ∃ R : Series d, Shapes R ∧ ∀ L : ℕ, ∀ [NeZero L], 2 < L →
      ∀ A B : Family d L, Agrees P A → Agrees Q B → Agrees R (bracket A B)

def ClosedLimits (d : Dim) : Prop :=
  ∀ (valid : ℕ → Prop) (T : ℕ → Systems d) (F : Systems d),
    (∀ i, Common valid (T i)) →
    (∀ L : ℕ, ∀ [NeZero L], 2 < L → valid L → SumsTo (fun i => T i L) (F L)) →
    Common valid F

variable {d : Dim} {L : ℕ} [NeZero L] {valid : ℕ → Prop}
    {P Q : Series d} {A B : Systems d}

def scaleShape (c : ℂ) (sh : Shape d) : Shape d := ⟨sh.sites,pSmul c sh.words⟩

lemma scale_term (c : ℂ) (p : Recipe d) (S : SetOfSites d L) :
    localTerm (p.map (scaleShape c)) S = c • localTerm p S := by
  induction p with
  | nil => simp [localTerm]
  | cons a p ih =>
    simp only [localTerm,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,smul_add,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [scaleShape,realize_pSmul]
    split <;> simp

lemma Common.add (ha : Common valid A) (hb : Common valid B) :
    Common valid (d := d) (fun L [NeZero L] => A L + B L) := by
  obtain ⟨P,hp,hA⟩ := ha
  obtain ⟨Q,hq,hB⟩ := hb
  refine ⟨fun n => P n ++ Q n,fun n sh hs =>
    (List.mem_append.mp hs).elim (hp n sh) (hq n sh),?_⟩
  intro L inst hl hv S hs
  dsimp only
  rw [Pi.add_apply,hA L hl hv S hs,hB L hl hv S hs,append_eq]

lemma Common.scale (ha : Common valid A) (c : ℂ) :
    Common valid (d := d) (fun L [NeZero L] => c • A L) := by
  obtain ⟨P,hp,hA⟩ := ha
  refine ⟨fun n => (P n).map (scaleShape c),?_,?_⟩
  · intro n sh hs
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hs
    exact hp n s hm
  · intro L inst hl hv S hs
    dsimp only
    rw [Pi.smul_apply,hA L hl hv S hs,scale_term]

lemma Common.diff (ha : Common valid A) (hb : Common valid B) :
    Common valid (d := d) (fun L [NeZero L] => A L - B L) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using ha.add (hb.scale (-1))

lemma Common.diagonal (ha : Common valid A) : Common valid (d := d) (fun L [NeZero L] => diag (A L)) := by
  obtain ⟨P,hp,hA⟩ := ha
  exact ⟨pinchDoublonsSeries P,pinchDoublonsSeries_shapes hp,
    fun L _ hl hv => pinchDoublonsSeries_agrees hp (hA L hl hv)⟩

lemma Common.off (ha : Common valid A) : Common valid (d := d) (fun L [NeZero L] => high (A L)) :=
  ha.diff ha.diagonal

lemma Common.generate (ha : Common valid A) (U : ℝ) :
    Common valid (d := d) (fun L [NeZero L] => generator U (A L)) := by
  obtain ⟨P,hp,hA⟩ := ha
  have h : Common valid (d := d) (fun L [NeZero L] => fun S => inverseD S (A L S)) :=
    ⟨inverseDSeries P,inverseDSeries_shapes hp,
      fun L _ hl hv => inverseDSeries_agrees hp (hA L hl hv)⟩
  exact h.scale ((U⁻¹:ℝ):ℂ)

lemma Common.commutator (ha : Common valid A) (hb : Common valid B) (h : ClosedBrackets d) :
    Common valid (d := d) (fun L [NeZero L] => bracket (A L) (B L)) := by
  obtain ⟨P,hp,hA⟩ := ha
  obtain ⟨Q,hq,hB⟩ := hb
  obtain ⟨R,hr,hR⟩ := h P Q hp hq
  exact ⟨R,hr,fun L _ hl hv => hR L hl _ _ (hA L hl hv) (hB L hl hv)⟩

lemma Common.power (ha : Common valid A) (hb : Common valid B) (h : ClosedBrackets d) (k : ℕ) :
    Common valid (d := d) (fun L [NeZero L] => adPower (A L) (B L) k) := by
  induction k with
  | zero => exact hb
  | succ k ih => exact ha.commutator ih h

lemma Common.term (ha : Common valid A) (h : ClosedBrackets d) (U : ℝ) (k : ℕ) :
    Common valid (d := d) (fun L [NeZero L] => stepTerm U (A L) k) :=
  (((ha.generate U).power ha h k).scale (k.factorial:ℂ)⁻¹).diff
    (((ha.generate U).power ha.off h k).scale ((k+1).factorial:ℂ)⁻¹)

end BeforeCut

end FixedU
