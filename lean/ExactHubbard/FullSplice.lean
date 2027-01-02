-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
public import FixedU.Marginals
public import FixedU.LocalBracket
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

private lemma localOn_natural_of_subset
    {P : Occupation d L} {s : SignRule (V d L × Fin 2)}
    {g : Occupation d L → ℝ}
    (hs : Swap.LocalSigns P s) (hg : Swap.Gauge s g)
    {S : SetOfSites d L} {B : Op d L}
    (hS : ∀ x ∈ S, ∀ σ : Fin 2, (x, σ) ∈ P)
    (hB : LocalOn S B) :
    Swap.Natural P g B := by
  induction hB with
  | zero => exact Swap.Natural.zero P g
  | one => exact Swap.Natural.one P g
  | @gen a b ha hb =>
    exact Swap.bilinear hs hg (hS a.1 ha a.2) (hS b.1 hb b.2)
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | neg _ h =>
    simpa only [zero_sub] using (Swap.Natural.zero P g).sub h
  | smul c _ h => exact h.smul c
  | mul _ _ h k => exact h.mul k

private lemma natural_eval_homogeneous
    {P : Occupation d L} {s : SignRule (V d L × Fin 2)}
    {g : Occupation d L → ℝ} {B : Op d L}
    (hg : Swap.Gauge s g) (hB : Swap.Natural P g B)
    (u v : Vec d L) :
    (∑ Y, expect B (Swap.splice P g u v Y)) =
      expect B u * ‖v‖^2 := by
  have hi := congrArg Complex.re (Swap.inner_splice P hg u v (B u) v)
  simpa [expect, hB u v, inner_self_eq_norm_sq_to_K,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re] using hi

private lemma splice_vectors_homogeneous (A : SetOfSites d L) (u v : Vec d L) :
    ∃ F : Occupation d L → Vec d L,
      (∑ Y, ‖F Y‖^2) = ‖u‖^2 * ‖v‖^2 ∧
      (∀ S ⊆ A, ∀ B : Op d L, LocalOn S B →
        (∑ Y, expect B (F Y)) = expect B u * ‖v‖^2) ∧
      (∀ S ⊆ Aᶜ, ∀ B : Op d L, LocalOn S B →
        (∑ Y, expect B (F Y)) = ‖u‖^2 * expect B v) := by
  classical
  let P : Occupation d L := Swap.sites (d := d) A
  obtain ⟨g, hg⟩ := Swap.gauge_exists (Swap.separate P)
  refine ⟨Swap.splice P g u v, ?_, ?_, ?_⟩
  · have hi := congrArg Complex.re (Swap.inner_splice P hg u v u v)
    simpa [inner_self_eq_norm_sq_to_K, Complex.re_sum,
      ← Complex.ofReal_pow, Complex.mul_re] using hi
  · intro S hS B hB
    have hn : Swap.Natural P g B := by
      refine localOn_natural_of_subset (Swap.inside P) hg ?_ hB
      intro x hx σ
      exact (Swap.sites_mem A x σ).mpr (hS hx)
    exact natural_eval_homogeneous hg hn u v
  · intro S hS B hB
    have hn : Swap.Natural Pᶜ g B := by
      refine localOn_natural_of_subset (Swap.outside P) hg ?_ hB
      intro x hx σ
      change (x, σ) ∈ (Swap.sites (d := d) A)ᶜ
      rw [Finset.mem_compl, Swap.sites_mem]
      exact Finset.mem_compl.mp (hS hx)
    calc
      (∑ Y, expect B (Swap.splice P g u v Y)) =
          ∑ Y, expect B (Swap.splice Pᶜ g v u Y) := by
        simp only [Swap.flip]
      _ = expect B v * ‖u‖^2 :=
        natural_eval_homogeneous hg hn v u
      _ = ‖u‖^2 * expect B v := mul_comm _ _

private lemma double_sum_mul {α β : Type} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

def ensembleOfFamily {α : Type} [Fintype α]
    (v : α → Vec d L) (hunit : (∑ a, ‖v a‖^2) = 1) : Ensemble d L where
  n := Fintype.card α
  v := fun i => v ((Fintype.equivFin α).symm i)
  unit := by
    calc
      (∑ i : Fin (Fintype.card α), ‖v ((Fintype.equivFin α).symm i)‖^2) =
          ∑ a : α, ‖v a‖^2 :=
        (Fintype.equivFin α).symm.sum_comp (fun a : α => ‖v a‖^2)
      _ = 1 := hunit

lemma ensembleOfFamily_avg {α : Type} [Fintype α]
    (v : α → Vec d L) (hunit : (∑ a, ‖v a‖^2) = 1) (B : Op d L) :
    (ensembleOfFamily v hunit).avg B = ∑ a : α, expect B (v a) := by
  change (∑ i : Fin (Fintype.card α),
    expect B (v ((Fintype.equivFin α).symm i))) = _
  exact (Fintype.equivFin α).symm.sum_comp
    (fun a : α => expect B (v a))

theorem splice_ensemble (A : SetOfSites d L) (f g : Ensemble d L) :
    ∃ Ξ : Ensemble d L,
      (∀ S ⊆ A, ∀ B : Op d L, LocalOn S B → Ξ.avg B = f.avg B) ∧
      (∀ S ⊆ Aᶜ, ∀ B : Op d L, LocalOn S B → Ξ.avg B = g.avg B) := by
  classical
  choose F hm hin hout using
    (fun (i : Fin f.n) (j : Fin g.n) =>
      splice_vectors_homogeneous A (f.v i) (g.v j))
  let I := Fin f.n × (Fin g.n × Occupation d L)
  let w : I → Vec d L := fun p => F p.1 p.2.1 p.2.2
  have hunit : (∑ p : I, ‖w p‖^2) = 1 := by
    calc
      (∑ p : I, ‖w p‖^2) =
          ∑ i : Fin f.n, ∑ j : Fin g.n, ∑ Y : Occupation d L,
            ‖F i j Y‖^2 := by
        simp only [I, w, Fintype.sum_prod_type]
      _ = ∑ i : Fin f.n, ∑ j : Fin g.n, ‖f.v i‖^2 * ‖g.v j‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hm i j
      _ = (∑ i : Fin f.n, ‖f.v i‖^2) *
          (∑ j : Fin g.n, ‖g.v j‖^2) :=
        double_sum_mul _ _
      _ = 1 := by rw [f.unit, g.unit, one_mul]
  let Ξ : Ensemble d L := ensembleOfFamily w hunit
  have hsum (B : Op d L) :
      Ξ.avg B =
        ∑ i : Fin f.n, ∑ j : Fin g.n, ∑ Y : Occupation d L,
          expect B (F i j Y) := by
    change (ensembleOfFamily w hunit).avg B = _
    rw [ensembleOfFamily_avg]
    simp only [I, w, Fintype.sum_prod_type]
  refine ⟨Ξ, ?_, ?_⟩
  · intro S hS B hB
    rw [hsum B]
    calc
      (∑ i : Fin f.n, ∑ j : Fin g.n, ∑ Y : Occupation d L,
          expect B (F i j Y)) =
          ∑ i : Fin f.n, ∑ j : Fin g.n,
            expect B (f.v i) * ‖g.v j‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hin i j S hS B hB
      _ = (∑ i : Fin f.n, expect B (f.v i)) *
          (∑ j : Fin g.n, ‖g.v j‖^2) :=
        double_sum_mul _ _
      _ = f.avg B := by
        rw [g.unit, mul_one]
        rfl
  · intro S hS B hB
    rw [hsum B]
    calc
      (∑ i : Fin f.n, ∑ j : Fin g.n, ∑ Y : Occupation d L,
          expect B (F i j Y)) =
          ∑ i : Fin f.n, ∑ j : Fin g.n,
            ‖f.v i‖^2 * expect B (g.v j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hout i j S hS B hB
      _ = (∑ i : Fin f.n, ‖f.v i‖^2) *
          (∑ j : Fin g.n, expect B (g.v j)) :=
        double_sum_mul _ _
      _ = g.avg B := by
        rw [f.unit, one_mul]
        rfl

end ExactHubbard.Leaf
