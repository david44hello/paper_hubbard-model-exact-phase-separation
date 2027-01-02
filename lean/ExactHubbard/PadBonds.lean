-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PadProperties
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join
variable {L n n' : ℕ} [NeZero L] {U μ B : ℝ}
  {A Y : SetOfSites d L} {f : Ensemble d L}
  {r : Recorded d L n} {r' : Recorded d L n'}

def stripCount (U : ℝ) (A : SetOfSites d L) (f : Ensemble d L) :=
  ∑ x ∈ zone (d := d) A (buffer d U), count f x

lemma pad_links (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hl : 3 ≤ L)
    (hy : Y ⊆ Aᶜ) (f : Ensemble d L) :
    incident ((pad A hu).applyTo f) U Y ≤ incident f U Y +
      4 * (d.toNat:ℝ) * (polaronR d U ^ 2 * f.avg (localDoublons (expandTwo (d := d) Y)) +
        17 * stripCount U A f) := by
  let T := pad (d := d) A hu
  let N := expandTwo (d := d) Y
  let w (x : V d L) := if x ∈ N then T.debit f x else 0
  have hw (x) : 0 ≤ w x := by unfold w; split <;> [exact T.debit_nn f x;exact le_rfl]
  have hh : ∑ x, w x = ∑ x ∈ N, T.debit f x := by
    rw [show (∑ x, w x) = ∑ x ∈ Finset.univ.filter (· ∈ N), T.debit f x by
      rw [Finset.sum_filter],Finset.filter_mem_eq_inter,Finset.univ_inter]
  apply le_trans (incident_compare hl w hw ?_)
  · rw [hh]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (debit_sum_local hu hy f) (by positivity)) _
  intro x y ha hm
  have hs := Finset.Subset.refl N
  obtain ⟨hx,hy⟩ := hm.elim (fun hx => adjacent_inside hs hx ha)
    (fun hy => (adjacent_inside hs hy ha.symm).symm)
  simp only [w,hx,hy,ite_true]
  exact T.link_change f hu hr ha

lemma pad_incident (hu : 4 ≤ U) (hp : 0 < U) (hr : 1 ≤ polaronR d U)
    (hl : 3 ≤ L) (hy : Y ⊆ Aᶜ) (h : f.RecordedBy r)
    (h' : ((pad A hp).applyTo f).RecordedBy r') :
    incident (projectedEnsemble r') U Y ≤ incident (projectedEnsemble r) U Y +
      548 * (d.toNat:ℝ) * polaronR d U ^ 2 * f.avg (localDoublons (expandTwo (d := d) Y)) +
      68 * (d.toNat:ℝ) * stripCount U A f := by
  have hs := Finset.Subset.refl (expandTwo (d := d) Y)
  have h₁ := incident_cost hu hl h' hs
  have h₂ := before_recording hu hl h hs
  have h₃ := pad_links hp hr hl hy f
  have h₄ := mul_le_mul_of_nonneg_left (double_total_falls (pad A hp) f (expandTwo (d := d) Y))
    (by positivity : 0 ≤ 272 * (d.toNat:ℝ) * polaronR d U^2)
  linarith only [h₁,h₂,h₃,h₄]

lemma pad_atoms (hp : 0 < U) (hy : Y ⊆ Aᶜ) (h : f.RecordedBy r)
    (h' : ((pad A hp).applyTo f).RecordedBy r') (hm : μ ∈ Set.Icc (0:ℝ) B) (a : ℝ) :
    ∑ x ∈ Y, atom (projectedEnsemble r') U a μ 0 x ≤
      (∑ x ∈ Y, atom (projectedEnsemble r) U a μ 0 x) + B * stripCount U A f := by
  let T := pad (d := d) A hp
  have hfee : ∑ x ∈ Y, T.fee f x ≤ stripCount U A f := by
    rw [stripCount]; unfold Strip.fee
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
      buffer_zone hp hy (Finset.mem_biUnion.mpr ⟨x,(Finset.mem_filter.mp hx).1,
        Finset.mem_insert_self _ _⟩) (Finset.mem_filter.mp hx).2) (fun _ _ _ => count_nonneg _ _)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hfee (hm.1.trans hm.2)) _)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [atom,atom,projected_D,projected_D,vacancy_eq h',vacancy_eq h,Strip.empty_eq,sine_loss]
  have he := (mul_le_mul_of_nonneg_left (T.sine_empty f x) hm.1).trans
    (mul_le_mul_of_nonneg_right hm.2 (T.fee_nn f x))
  unfold T at he ⊢
  linarith only [he]

end ExactHubbard.Restore
