-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalWave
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

open Join
variable {d : Dim} {L : ℕ} [NeZero L] {n j : ℕ} {r : Recorded d L n} {r' : Recorded d L j}
    {f : Ensemble d L} {g : TJConf (V d L) → ℝ} {x : V d L}
    {κ : Type} [Fintype κ] {F : TJConf (V d L) → EuclideanSpace ℂ κ}

def numberKernel (g : TJConf (V d L) → ℝ) (r : Recorded d L n) (a b : TJConf (V d L)) :=
  ⟪byNumber (projectedFamily r g) a,byNumber (projectedFamily r g) b⟫_ℂ

lemma raw_congr {g' : TJConf (V d L) → ℝ} (hL : 1 < L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hg' : IsLocalGauge (torusGraph d.toNat L) g') (r : Recorded d L n)
    (a b : TJConf (V d L)) (he : (holes a).card = (holes b).card) :
    rawKernel g r a b = rawKernel g' r a b := by
  have h := same_sector_gauge hL hg hg' b a he.symm
  rw [rawKernel,rawKernel,PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [projectedFamily,WithLp.ofLp_toLp,Recorded.waves,LocalGauge.gauged,
    RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,h,Complex.ofReal_mul]
  ring

lemma number_step (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {col : V d L → Bool} (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (t : ℝ) (hr : f.RecordedBy r) (hr' : (step x t f).RecordedBy r') :
    numberKernel g r' = evolve x t (numberKernel g r) := by
  have hc' : IsLocalGauge (torusGraph d.toNat L) (standardGauge col) :=
    colour_gauge _ hc (one_mul 1) (one_mul 1)
  funext a b
  by_cases he : (holes a).card = (holes b).card
  · have hn (a b : TJConf (V d L)) (hab : (holes a).card = (holes b).card) :
        rawKernel (standardGauge col) r a b = numberKernel g r a b := by
      rw [raw_congr hL hc' hg r a b hab,numberKernel,byNumber_inner,ite_eq_left hab]
      rfl
    refine Eq.trans ?_ (evolve_congr a b _ hn he x t)
    rw [numberKernel,byNumber_inner,ite_eq_left he,← step_kernel t col a b hr hr' he]
    exact raw_congr hL hg hc' r' a b he
  rw [evolve,numberKernel,numberKernel,byNumber_inner,byNumber_inner,
    ite_eq_right he,ite_eq_right he,mul_zero,zero_add]
  split
  · rename_i h
    have hn : (holes (unfillHoles {x} a)).card ≠ (holes (unfillHoles {x} b)).card := by
      rw [unfill_one,unfill_one,Finset.card_insert_of_notMem (by simp [h.1]),
        Finset.card_insert_of_notMem (by simp [h.2])]
      omega
    rw [numberKernel,byNumber_inner,ite_eq_right hn,mul_zero]
  rfl

lemma run_kernel (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {col : V d L → Bool} (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (θ : V d L → ℝ) (hr : f.RecordedBy r) (xs : List (V d L)) (hn : xs.Nodup)
    (hr' : (run θ f xs).RecordedBy r') :
    numberKernel g r' = cutDensity θ xs.toFinset (numberKernel g r) := by
  induction xs generalizing j with
  | nil =>
    funext a b
    rw [List.toFinset_nil,cut_density_empty,numberKernel,numberKernel,byNumber_inner,byNumber_inner]
    split
    · rename_i he
      change f.RecordedBy r' at hr'
      exact (recorded_gram (∅ : Region d L) hr' hc (one_mul 1) hL hg a b he).symm.trans
        (recorded_gram (∅ : Region d L) hr hc (one_mul 1) hL hg a b he)
    rfl
  | cons x xs ih =>
    obtain ⟨j₁,r₁,h₁⟩ := Leaf.recorded_exists (run θ f xs)
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [run] at hr'
    rw [number_step hL hg hc _ h₁ hr',ih hn h₁,List.toFinset_cons]
    exact funext fun a => funext fun b =>
      (cut_density_insert θ a b _ (by simpa using hx : x ∉ xs.toFinset)).symm

theorem records_removed (hL : 1 < L) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hb : Bipartite (torusGraph d.toNat L)) (h : Records g f F)
    (θ : V d L → ℝ) (S : Region d L) (hz : ∀ x ∉ S, θ x = 0) :
    Records g (run θ f S.toList) (removeHolesEuclidean (stdSign _) 0 θ F) := by
  obtain ⟨n,r,hr,he⟩ := h
  obtain ⟨col,hc⟩ := hb
  obtain ⟨j,r',hr'⟩ := Leaf.recorded_exists (run θ f S.toList)
  refine ⟨_,r',hr',fun a b => ?_⟩
  change _ = numberKernel g r' a b
  rw [run_kernel hL hg hc θ hr S.toList (Finset.nodup_toList _) hr',
    Finset.toList_toFinset,cut_wave θ a b F hz]
  rw [show (fun x y => ⟪F x,F y⟫_ℂ) = numberKernel g r from funext fun x => funext (he x)]

end ExactHubbard.Coherent
