-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TriColumn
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}

def sliceSign (s : SignRule (V d L)) (w : V d L → ℝ) (A : SetOfSites d L)
    (ζ : TJConf ↥A) :=
  orient (liftSign s) (occupy (d := d) A ζ) * ∏ x ∈ holes ζ, w x.val

lemma slice_sq (s : SignRule (V d L)) {w : V d L → ℝ} (hw : ∀ x, w x * w x = 1)
    (A : SetOfSites d L) (ζ : TJConf ↥A) :
    sliceSign (d := d) s w A ζ * sliceSign (d := d) s w A ζ = 1 := by
  rw [sliceSign,mul_mul_mul_comm,orient_sq,one_mul]
  exact prod_mul_self_eq_one _ _ fun x => hw x.val

lemma slice_equal {s t : SignRule (V d L)} {u v : V d L → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, s.sgn x y = t.sgn x y)
    (he : ∀ z : ↥A, u z.val = v z.val) :
    sliceSign (d := d) s u A = sliceSign (d := d) t v A := by
  funext ζ
  unfold sliceSign
  congr 1
  · apply orient_equal
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy
    have hx' := (Swap.sites_mem A x i).mp (occupy_subset (d := d) ζ hx)
    have hy' := (Swap.sites_mem A y j).mp (occupy_subset (d := d) ζ hy)
    simp only [liftSign,h x hx' y hy']
  exact Finset.prod_congr rfl fun z _ => he z

def interiorSign (ε : V d L → Bool) (t : ℝ) (A : SetOfSites d L) :=
  sliceSign (d := d) (regionGlueSign A) (colourWeight t ε (regionGlueSign A)) A

def layerSign (h : Disjoint A B) (ε : V d L → Bool) :=
  sliceSign (d := d) (triSign h) (colourWeight 1 ε (triSign h)) (layer A B)

theorem layer_sign_sq (h : Disjoint A B) (ε : V d L → Bool)
    (ζ : TJConf ↥(layer A B)) :
    layerSign h ε ζ * layerSign h ε ζ = 1 :=
  slice_sq (d := d) (triSign h) (colour_sq (one_mul 1) ε _) _ ζ

lemma slice_first (h : Disjoint A B) (ε : V d L → Bool) :
    sliceSign (d := d) (triSign h) (colourWeight 1 ε (triSign h)) A =
      interiorSign (d := d) ε 1 A := by
  apply slice_equal
  · exact fun x _ y hy => first_column h x ⟨y,hy⟩
  intro z
  rw [colourWeight,colourWeight,first_colSign h z]

lemma slice_second (h : Disjoint A B) (ε : V d L → Bool) :
    sliceSign (d := d) (triSign h) (colourWeight 1 ε (triSign h)) B =
      interiorSign (d := d) ε (prefixSign (d := d) A) B := by
  apply slice_equal
  · intro x hx y hy
    simpa only [ite_eq_right (Finset.disjoint_right.mp h hx),one_mul]
      using second_column h x ⟨y,hy⟩
  intro z
  rw [colourWeight,colourWeight,second_colSign h z,prefixSign,one_mul,mul_assoc]

lemma ordered_sq (A : SetOfSites d L) (X : Occupation d L) :
    ordered (d := d) A X * ordered (d := d) A X = 1 := order_sq _ _

lemma tri_orient (h : Disjoint A B) (ζ : TJConf (V d L)) :
    let F := orient (liftSign (triSign h))
    (ordered (d := d) (A ∪ B) ∅ * ordered (d := d) A ∅ * F (emb ζ)) *
      triOrder (d := d) A B (emb ζ) =
      F (occupy A (restrConf A ζ)) * F (occupy B (restrConf B ζ)) *
        F (occupy (layer A B) (restrConf (layer A B) ζ)) := by
  intro F
  let X := emb ζ ∩ Swap.sites (A ∪ B)
  have h₁ : F (emb ζ) * ordered (d := d) (A ∪ B) (emb ζ) =
      ordered (d := d) (A ∪ B) ∅ * (F X * F (emb ζ \ Swap.sites (A ∪ B))) :=
    orient_cut (triSign h) _ _ (fun _ hx _ hy => tri_outer h hx hy)
  have h₂ : F X * ordered (d := d) A X =
      ordered (d := d) A ∅ * (F (X ∩ Swap.sites A) * F (X \ Swap.sites A)) :=
    orient_cut (triSign h) _ _ (fun x hx y hy =>
      (first_column h x ⟨y,hy⟩).trans (region_out hx hy))
  have ha : X ∩ Swap.sites A = emb ζ ∩ Swap.sites A := by
    ext ⟨x,s⟩; simp only [X,Finset.mem_inter,Swap.sites_mem,Finset.mem_union]; tauto
  have hb : X \ Swap.sites A = emb ζ ∩ Swap.sites B := by
    ext ⟨x,s⟩
    have hh : x ∈ B → x ∉ A := fun hx => Finset.disjoint_right.mp h hx
    simp only [X,Finset.mem_inter,Finset.mem_sdiff,Swap.sites_mem,Finset.mem_union]
    tauto
  have hc : emb ζ \ Swap.sites (A ∪ B) = emb ζ ∩ Swap.sites (layer A B) := by
    ext ⟨x,s⟩; simp [Swap.sites_mem,not_or]
  rw [triOrder,mul_assoc,mul_assoc,← mul_assoc (F (emb ζ)),h₁]
  change _ * (_ * (ordered (d := d) (A ∪ B) ∅ * (F X * _) * ordered (d := d) A X)) = _
  rw [mul_assoc (ordered (d := d) (A ∪ B) ∅),mul_right_comm (F X),h₂,
    ha,hb,hc,occupy_restrict,occupy_restrict,occupy_restrict]
  generalize F (emb ζ ∩ Swap.sites A) = a
  generalize F (emb ζ ∩ Swap.sites B) = b
  generalize F (emb ζ ∩ Swap.sites (layer A B)) = c
  linear_combination ((ordered (d := d) A ∅)^2 * a * b * c) * ordered_sq (d := d) (A ∪ B) ∅ +
    (a*b*c) * ordered_sq (d := d) A ∅

end ExactHubbard.Coherent
