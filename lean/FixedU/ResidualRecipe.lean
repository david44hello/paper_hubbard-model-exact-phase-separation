-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RecipeCut
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P Q : Series d}
  {A B : Family d L} {U c C κ : ℝ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

def negShape (sh : Shape d) : Shape d :=
  ⟨sh.sites,sh.words.map fun w => (-w.1,w.2)⟩

def negRecipe (p : Recipe d) := p.map negShape

lemma neg_realize (sh : Shape d) (x : V d L) :
    realize (d := d) x (negShape sh).words = -realize (d := d) x sh.words := by
  rcases sh with ⟨sites,words⟩
  induction words with
  | nil => simp [negShape,realize]
  | cons a words ih =>
    simp only [negShape,realize,List.map_cons,List.sum_cons,neg_smul] at ih ⊢
    rw [ih]; abel

lemma neg_eq (p : Recipe d) (S : SetOfSites d L) :
    localTerm (negRecipe p) S = -localTerm p S := by
  induction p with
  | nil => simp [negRecipe,localTerm]
  | cons sh p ih =>
    have h1 : localTerm [negShape sh] S = -localTerm [sh] S := by
      simp only [localTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [neg_realize]
      change (if sh.sites.image (place (d := d) x) = S then _ else _) = _
      split <;> simp
    change localTerm ([negShape sh] ++ negRecipe p) S = -localTerm ([sh] ++ p) S
    rw [append_eq,append_eq,h1,ih]; abel

lemma fits_neg {p : Recipe d} (hp : Fits r p) : Fits r (negRecipe p) := by
  intro sh hsh
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hsh
  exact hp s hs

def remainderRecipe (r : ℕ) (P Q : Series d) :=
  pack P (r+1) ++ negRecipe (pack Q (r+1))

lemma remainder_fits (hP : Shapes P) (hQ : Shapes Q) (r : ℕ) :
    Fits r (remainderRecipe r P Q) :=
  (pack_fits hP r).append (fits_neg (pack_fits hQ r))

lemma remainder_local (hP : Shapes P) (hQ : Shapes Q) (ha : Agrees P A)
    (hb : Agrees Q B) (hr : r < L) (S : SetOfSites d L) :
    localTerm (remainderRecipe r P Q) S = keep r (A-B) S := by
  rw [remainderRecipe,append_eq,neg_eq,pack_eq hP ha hr,pack_eq hQ hb hr]
  simp only [Nat.lt_succ_iff,keep,Pi.sub_apply]
  split <;> simp [sub_eq_add_neg]

lemma norm_compress (T : Op d L) : onorm (d := d) (compress (d := d) T) ≤ onorm (d := d) T := by
  refine onorm_le_of_bound _ (onorm_nonneg _) fun ψ => ?_
  simp only [compress,Module.End.mul_apply]
  exact (norm_projectionOp_le _).trans
    (((LinearMap.toContinuousLinearMap T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_projectionOp_le ψ) (onorm_nonneg _)))

theorem Dressed.fourth (h : Dressed Y A B U c C κ n) (hk : 0 < κ)
    (hP : Shapes P) (hQ : Shapes Q) (ha : Agrees P A)
    (hb : Agrees Q (second d L U)) (hr : r < L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then (S.card:ℝ)^4 *
      onorm (d := d) (compress (d := d) (localTerm (remainderRecipe r P Q) S)) else 0) ≤
      24 / κ^4 * (C / U^2) := by
  refine le_trans ?_ (fourth_moment h.correction hk x)
  refine Finset.sum_le_sum fun S _ => ?_
  rw [remainder_local hP hQ ha hb hr]
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_compress _).trans
    unfold keep
    split
    · exact le_rfl
    · simp [onorm]
  · exact le_rfl

end BeforeCut

end FixedU
