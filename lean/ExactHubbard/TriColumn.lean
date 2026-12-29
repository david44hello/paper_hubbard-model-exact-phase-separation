-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockGauge
public import ExactHubbard.BlockConfig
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

lemma region_out {x y : V d L} (hx : x ∉ A) (hy : y ∈ A) :
    (regionGlueSign A).sgn x y = 1 :=
  Tensor.glue_rl (regionEquiv A) (stdSign ↥A) (stdSign ↥Aᶜ) ⟨x,Finset.mem_compl.mpr hx⟩ ⟨y,hy⟩

lemma first_column (h : Disjoint A B) (x : V d L) (y : ↥A) :
    (triSign h).sgn x y.val = (regionGlueSign A).sgn x y.val := by
  by_cases hx : x ∈ A
  · simp [triSign,Tensor.glue,triEquiv,regionGlueSign,regionEquiv,hx,y.property]
  rw [region_out hx y.property]
  by_cases hb : x ∈ B <;> simp [triSign,Tensor.glue,triEquiv,hx,hb,y.property]

lemma second_column (h : Disjoint A B) (x : V d L) (y : ↥B) :
    (triSign h).sgn x y.val = (if x ∈ A then -1 else 1) * (regionGlueSign B).sgn x y.val := by
  have hy := Finset.disjoint_right.mp h y.property
  by_cases hx : x ∈ A
  · rw [region_out (Finset.disjoint_left.mp h hx) y.property]
    simp [triSign,Tensor.glue,triEquiv,hx,hy,y.property]
  by_cases hb : x ∈ B <;>
    simp [triSign,Tensor.glue,triEquiv,regionGlueSign,regionEquiv,hx,hb,hy,y.property]

lemma first_colSign (h : Disjoint A B) (y : ↥A) :
    colSign (triSign h) y.val = colSign (regionGlueSign A) y.val :=
  Finset.prod_congr rfl fun x _ => first_column h x y

lemma second_colSign (h : Disjoint A B) (y : ↥B) :
    colSign (triSign h) y.val = (-1:ℝ)^A.card * colSign (regionGlueSign B) y.val := by
  unfold colSign
  simp_rw [second_column h _ y]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const]
  have he : ((Finset.univ : Finset (V d L)).erase y.val).filter (· ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,and_iff_right_iff_imp]
    exact fun hx he => Finset.disjoint_left.mp h hx (he.symm ▸ y.property)
  rw [he]

def prefixSign (A : SetOfSites d L) : ℝ := (-1)^A.card

lemma prefix_sq (A : SetOfSites d L) :
    prefixSign (d := d) A * prefixSign (d := d) A = 1 := by
  rw [prefixSign,← mul_pow]; norm_num

lemma tri_outer (h : Disjoint A B) {x y : V d L} (hx : x ∉ A ∪ B) (hy : y ∈ A ∪ B) :
    (triSign h).sgn x y = 1 := by
  obtain ⟨ha,hb⟩ := not_or.mp (mt Finset.mem_union.mpr hx)
  rcases Finset.mem_union.mp hy with hy|hy
  · exact (first_column h x ⟨y,hy⟩).trans (region_out ha hy)
  simpa only [ite_eq_right ha,one_mul,region_out hb hy] using second_column h x ⟨y,hy⟩

lemma orient_cut (s : SignRule (V d L)) (A : SetOfSites d L) (X : Occupation d L)
    (h : ∀ x ∉ A, ∀ y ∈ A, s.sgn x y = 1) :
    orient (liftSign s) X * ordered (d := d) A X =
      ordered (d := d) A ∅ * (orient (liftSign s) (X ∩ Swap.sites A) *
        orient (liftSign s) (X \ Swap.sites A)) := by
  have he := orient_join (liftSign s) (P := Swap.sites A)
    (X := X ∩ Swap.sites A) (Y := X \ Swap.sites A)
    Finset.inter_subset_right Finset.sdiff_disjoint (by
      rintro ⟨x,i⟩ hx ⟨y,j⟩ hy
      have h₁ : x ∉ A := mt (Swap.sites_mem _ _ _).mpr (Finset.mem_sdiff.mp hx).2
      have h₂ := (Swap.sites_mem _ _ _).mp (Finset.mem_inter.mp hy).2
      have hn : x ≠ y := fun he => h₁ (he.symm ▸ h₂)
      simp [liftSign,hn,h x h₁ y h₂])
  rw [show (X ∩ Swap.sites A) ∪ (X \ Swap.sites A) = X by
    ext; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto] at he
  exact he

end ExactHubbard.Coherent
