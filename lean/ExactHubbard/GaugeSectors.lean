-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JoinedGauge
public import FixedU.BRecPoly
public import HubbardCoexistence.Phys.Compare.Fill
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

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} {g f : TJConf W → ℝ}

lemma ratio_agree {a b c d : ℝ} (hc : c*c = 1) (hb : b*b = 1)
    (h : a*c = b*d) : a*b = c*d := by
  linear_combination b*c*h - (a*b)*hc + (c*d)*hb

lemma adjacent_sign (hg : IsLocalGauge G g) (hf : IsLocalGauge G f)
    {x y : W} (ha : G.Adj x y) (η : TJConf W) :
    g (swapAt x y η) * f (swapAt x y η) = g η * f η := by
  apply ratio_agree (hg.sq_one η) (hf.sq_one _)
  cases hx : η x with
  | none =>
    cases hy : η y with
    | none =>
      have hs : swapAt x y η = η := by
        funext i
        by_cases hix : i = x
        · rw [hix,swapAt_left,hx,hy]
        by_cases hiy : i = y
        · rw [hiy,swapAt_right,hx,hy]
        exact swapAt_of_ne hix hiy η
      rw [hs,hg.sq_one,hf.sq_one]
    | some j =>
      apply mul_right_cancel₀ (show holeSign (stdSign W) x y η ≠ 0 by
        rw [holeSign_eq_hopAmp]; intro h0
        have he := hopAmp_mul_self (stdSign W) y x (holes η)
        simp [h0] at he)
      exact (hg.hop x y η j ha hx hy).symm.trans (hf.hop x y η j ha hx hy)
  | some i =>
    cases hy : η y with
    | none =>
      rw [swapAt_comm]
      apply mul_right_cancel₀ (show holeSign (stdSign W) y x η ≠ 0 by
        rw [holeSign_eq_hopAmp]; intro h0
        have he := hopAmp_mul_self (stdSign W) x y (holes η)
        simp [h0] at he)
      exact (hg.hop y x η i ha.symm hy hx).symm.trans (hf.hop y x η i ha.symm hy hx)
    | some j =>
      by_cases h : i = j
      · subst j
        have hs : swapAt x y η = η := by
          funext a
          by_cases hax : a = x
          · rw [hax,swapAt_left,hx,hy]
          by_cases hay : a = y
          · rw [hay,swapAt_right,hx,hy]
          exact swapAt_of_ne hax hay η
        rw [hs,hg.sq_one,hf.sq_one]
      exact neg_injective ((hg.exchange x y η j i ha hx hy h).symm.trans
        (hf.exchange x y η j i ha hx hy h))

omit [Fintype W] in
lemma path_swap {F : TJConf W → ℝ} (hF : ∀ x y, G.Adj x y →
    ∀ η, F (swapAt x y η) = F η) {x y : W} (p : G.Walk x y) :
    ∀ η, F (swapAt x y η) = F η := by
  induction p with
  | nil => intro η; simp [swapAt]
  | @cons x y z h p ih =>
    intro η
    by_cases hz : z = x
    · subst z; simp [swapAt]
    by_cases hy : z = y
    · subst z; exact hF _ _ h η
    have he : swapAt x z η = swapAt x y (swapAt y z (swapAt x y η)) := by
      funext a
      have hx := h.ne
      simp [swapAt,Equiv.swap_apply_def]
      split_ifs <;> first | rfl | grind
    rw [he,hF _ _ h,ih,hF _ _ h]

def mismatch (η ξ : TJConf W) := Finset.univ.filter fun x => η x ≠ ξ x

theorem equal_count (hc : ∀ x y, G.Reachable x y) (hg : IsLocalGauge G g)
    (hf : IsLocalGauge G f) (ξ : TJConf W) :
    ∀ η, (holes η).card = (holes ξ).card → g η * f η = g ξ * f ξ := by
  let F := fun η => g η * f η
  have hs (x y : W) (η : TJConf W) : F (swapAt x y η) = F η :=
    path_swap (G := G) (F := F) (fun _ _ h => adjacent_sign hg hf h) (hc x y).some η
  intro η
  induction η using WellFounded.induction (measure (fun η => (mismatch η ξ).card)).wf with
  | h η ih =>
    intro he
    by_cases hh : holes η = holes ξ
    · by_cases h : η = ξ
      · rw [h]
      obtain ⟨x,hx⟩ := Function.ne_iff.mp h
      have hx' : η x = none ↔ ξ x = none := by rw [← mem_holes,← mem_holes,hh]
      have hn : η x ≠ none := fun h0 => hx (h0.trans (hx'.mp h0).symm)
      obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (mt hx'.mpr hn)
      have hij : i ≠ j := by rintro rfl; exact hx (hi.trans hj.symm)
      let θ := Function.update η x (some j)
      have hθ : g θ * f θ = g η * f η :=
        ratio_agree (hg.sq_one η) (hf.sq_one θ)
          ((hg.spin x η j i hi hij).symm.trans (hf.spin x η j i hi hij))
      rw [← hθ]
      refine ih θ (Finset.card_lt_card ?_) (by rw [LocalGauge.holes_update j hn,he])
      refine ⟨?_,fun hsub => ?_⟩
      · intro a ha
        by_cases hax : a = x
        · simp [mismatch,θ,hax,hj] at ha
        simpa [mismatch,θ,hax] using ha
      · have ht := hsub (show x ∈ mismatch η ξ by simp [mismatch,hx])
        simp [mismatch,θ,hj] at ht
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (show ¬holes η ⊆ holes ξ from
      fun h => hh (Finset.eq_of_subset_of_card_le h he.ge))
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp (show ¬holes ξ ⊆ holes η from
      fun h => hh (Finset.eq_of_subset_of_card_le h he.le).symm)
    simp only [mem_holes] at hx hx' hy hy'
    change F η = F ξ
    rw [← hs x y η]
    refine ih _ (Finset.card_lt_card ?_) ((Compare.card_holes_swapAt hx hy').trans he)
    refine ⟨?_,fun hsub => ?_⟩
    · intro a ha
      by_cases hax : a = x
      · simp [mismatch,hax,hx,Ne.symm hx']
      by_cases hay : a = y
      · simp [mismatch,hay,hy,hy']
      simpa only [mismatch,Finset.mem_filter,swapAt_of_ne hax hay] using ha
    · have ht := hsub (show y ∈ mismatch η ξ by simp [mismatch,hy,hy'])
      simp [mismatch,swapAt_right,hx,hy] at ht


variable {d : Dim} {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma torus_step_reachable (hL : 1 < L) (x : V d L) (j : Fin d.toNat) (n : ℕ) :
    (torusGraph d.toNat L).Reachable x (x + Pi.single j (n : ZMod L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Pi.single_add,← add_assoc]
    exact ih.trans (BeforeCut.torusBond_adj hL j _).reachable

lemma torus_reachable (hL : 1 < L) (x y : V d L) : (torusGraph d.toNat L).Reachable x y := by
  have hs (F : Finset (Fin d.toNat)) :
      (torusGraph d.toNat L).Reachable x (x + ∑ j ∈ F, Pi.single j (y j - x j)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi,add_comm (Pi.single i _),← add_assoc]
      have ha := torus_step_reachable (d := d) hL
        (x + ∑ j ∈ F, Pi.single j (y j - x j)) i (y i - x i).val
      rw [ZMod.natCast_zmod_val] at ha
      exact ih.trans ha
  have he : x + ∑ j, Pi.single j (y j - x j) = y := by
    funext i
    rw [Pi.add_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · simp
  exact he ▸ hs Finset.univ



lemma same_sector_gauge {g f : TJConf (V d L) → ℝ} (hL : 1 < L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hf : IsLocalGauge (torusGraph d.toNat L) f) (η ζ : TJConf (V d L))
    (he : (holes η).card = (holes ζ).card) :
    g η * g ζ = f η * f ζ :=
  ratio_agree (hf.sq_one η) (hg.sq_one ζ)
    (equal_count (torus_reachable (d := d) hL) hg hf ζ η he)

end ExactHubbard.Coherent
