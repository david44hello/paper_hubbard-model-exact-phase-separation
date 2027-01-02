-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JoinedGauge
public import ExactHubbard.MeasuredInterior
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {t : ℝ} {ε : V d L → Bool}

lemma occupy_outside (b : TJConf ↥Aᶜ) :
    Disjoint (occupy (d := d) Aᶜ b) (Swap.sites A) := by
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨x,i⟩ hx hi
  exact Finset.mem_compl.mp ((Swap.sites_mem _ _ _).mp (occupy_subset (d := d) b hx))
    ((Swap.sites_mem _ _ _).mp hi)

lemma exterior_support (A D : SetOfSites d L) (ψ : Vec d L) (X Y : Occupation d L)
    (hne : separate A (ordered (d := d) A) (erase (d := d) Aᶜ D ψ) X Y ≠ 0) :
    Y ∈ Set.range (occupy (d := d) Aᶜ) := by
  unfold ordered at hne
  rw [separate_formula] at hne
  split at hne
  · rename_i h
    have he := right_ne_zero_of_mul hne
    rw [erase_entry] at he
    have hd := no_inner_pair (left_ne_zero_of_mul he)
    have hsub : Y ⊆ Swap.sites (d := d) Aᶜ := by
      rintro ⟨x,i⟩ hx
      exact (Swap.sites_mem _ _ _).mpr (Finset.mem_compl.mpr (fun ha =>
        Finset.disjoint_left.mp h.2 hx ((Swap.sites_mem _ _ _).mpr ha)))
    have hy : NoDouble Y := by
      rintro x ⟨h₀,h₁⟩
      have ha := (Swap.sites_mem _ _ _).mp (hsub h₀)
      have hm : x ∈ Aᶜ ∩ FixedU.doublons (d := d) (X ∪ Y) := Finset.mem_inter.mpr
        ⟨ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_union_right _ h₀,
          Finset.mem_union_right _ h₁⟩⟩
      rw [hd] at hm
      exact Finset.notMem_empty _ hm
    obtain ⟨ζ,hζ⟩ := exists_emb_of_noDouble hy
    exact ⟨restrConf Aᶜ ζ,by rw [occupy_restrict,hζ,Finset.inter_eq_left.mpr hsub]⟩
  contradiction

abbrev OuterIdx (A : SetOfSites d L) (f : Ensemble d L) := Fin f.n × ↥(Aᶜ.powerset)

def outerVec (A : SetOfSites d L) (f : Ensemble d L) (i : OuterIdx A f) :=
  erase (d := d) Aᶜ i.2.val (f.v i.1)

def outerRows (A : SetOfSites d L) (ε : V d L → Bool) (t : ℝ) (f : Ensemble d L)
    (i : OuterIdx A f) (X : Occupation d L) (b : TJConf ↥Aᶜ) :=
  (outerSign (d := d) ε t A b : ℂ) *
    separate A (ordered (d := d) A) (outerVec A f i) X (occupy Aᶜ b)

lemma outer_gram (A : SetOfSites d L) (ε : V d L → Bool) (ht : t*t = 1) (f : Ensemble d L) :
    rowGram (d := d) (outerRows A ε t f) =
      fun X Y => ∑ i, ⟪separate A (ordered (d := d) A) (outerVec A f i) X,
        separate A (ordered (d := d) A) (outerVec A f i) Y⟫_ℂ := by
  funext X Y
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply]
  refine Fintype.sum_of_injective _ (occupy_injective (d := d) Aᶜ) _ _ ?_ ?_
  · intro Z hz
    rw [show separate A (ordered (d := d) A) (outerVec A f i) X Z = 0 from
      of_not_not fun hh => hz (exterior_support A _ _ _ _ hh),inner_zero_left]
  intro b
  have he : outerSign (d := d) ε t A b * outerSign (d := d) ε t A b = 1 :=
    slice_sq _ (colour_sq ht _ _) _ _
  simp only [outerRows,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul]

lemma outer_eval (A : SetOfSites d L) (ε : V d L → Bool) (ht : t*t = 1)
    (f : Ensemble d L) (T : Op d L) (h : LocalOn A T) :
    (eval (d := d) T (rowGram (d := d) (outerRows A ε t f))).re = f.avg T := by
  rw [outer_gram A ε ht f,← eval_sum T (fun i X Y =>
    ⟪separate A (ordered (d := d) A) (outerVec A f i) X,
      separate A (ordered (d := d) A) (outerVec A f i) Y⟫_ℂ)]
  unfold ordered
  simp_rw [fun i => split_trace (canonical_order A) (outerVec A f i) h,Complex.re_sum]
  change (∑ i : Fin f.n × ↥(Aᶜ.powerset), expect T (outerVec A f i)) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_attach Aᶜ.powerset (fun D =>
    expect T (erase (d := d) Aᶜ D (f.v i)))).trans
      (mean_outside (f.v i) h.outside (Finset.disjoint_left.mpr fun _ hx => Finset.mem_compl.mp hx))

end ExactHubbard.Coherent
