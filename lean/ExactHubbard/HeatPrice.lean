-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FullNeighbors
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {T : Region d L}
    {U b c₅ : ℝ} {a : V d L} {g : TJConf (V d L) → ℝ} {ψ : Vec d L}
    {P : Recorded d L n} {f : Ensemble d L}

def extra (s : G.Record) (f : Ensemble d L) (a : V d L) :=
  (2:ℝ)^d.toNat * f.avg (localDoublons (Absorb.fiveCube d L G.q a ∩ G.nearSites s))

lemma extra_nonneg (s : G.Record) (f : Ensemble d L) (a : V d L) : 0 ≤ G.extra s f a :=
  mul_nonneg (by positivity) (D_pos _ _)

lemma weighted_band (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M)
    (ha : a ∈ corners d L G.q) (h₁ : G.closeToEdge s .full (r-3) a)
    (h₂ : ¬ G.closeToEdge s .full (r-8) a) :
    let f := Pure (d := d) ψ hn
    let T := neighborhood d G.q 1 a
    ∑ x, G.fraction T x * f.avg (emptyOp x) ≤
      (3:ℝ)^d.toNat * (3 * rhoStarConst d * G.scale U 0 ^ d.toNat) +
        f.avg (localDoublons (Absorb.fiveCube d L G.q a ∩ G.nearSites s)) := by
  intro f T
  let A := Absorb.fiveCube d L G.q a ∩ G.nearSites s
  have ha' (z) (hz : z ∈ T) := G.full_neighbor hr ha h₁ h₂ hz
  have ht : T ⊆ G.collar s (r-2) := fun z hz => (ha' z hz).1
  have hT : T ⊆ G.centers 0 := ht.trans (Finset.filter_subset _ _)
  have hsup (x) (hx : G.fraction T x ≠ 0) : x ∈ A :=
    Finset.mem_inter.mpr ⟨G.three_to_five ha hx,G.near_support ht (by omega) hx⟩
  have hd : (∑ x, G.fraction T x * f.avg (doubleOp x)) ≤ f.avg (localDoublons A) := by
    rw [localDoublons,avg_sum,← Finset.sum_subset (Finset.subset_univ A)
      (f := fun x => G.fraction T x * f.avg (doubleOp x))
      (fun x _ hx => by rw [not_ne_iff.mp (mt (hsup x) hx),zero_mul])]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (avg_double f x) (G.fraction_mem hT x).2
  have hc := G.mean_fraction hn T
  have hh := Finset.sum_le_sum (s := T) fun z hz => G.full_upper hu hb hs ho hn
    (G.collar_mono s (by omega) (ht hz)) (ha' z hz).2
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul] at hh
  have hcard : (T.card:ℝ) ≤ (3:ℝ)^d.toNat := by
    exact_mod_cast neighborhood_card (d := d) (L := L) (q := G.q) (r := 1) a
  have hp := Sec1.rhoStarConst_pos d
  have hs' := G.positive_scale hu 0
  have hb' := hh.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum] at hc
  dsimp only [A,f] at hd ⊢
  linarith only [hd,hc,hb']

theorem hot_band (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (t : Draw d G.q) (hP : (G.cleared s t hu (Pure (d := d) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M)
    (ha : a ∈ corners d L G.q) (h₁ : G.closeToEdge s .full (r-3) a)
    (h₂ : ¬ G.closeToEdge s .full (r-8) a) :
    let Y := projectedFamily (numbered P) g
    occupation d (enlarged d L G.q a) Y ≤
      3 * (6:ℝ)^d.toNat * rhoStarConst d * (WeakExchange.width d (exchangeJ U) G.q)^d.toNat *
        nsq Y + G.extra s (Pure (d := d) ψ hn) a := by
  intro Y
  let f := Pure (d := d) ψ hn
  let T := neighborhood d G.q 1 a
  have hT : T ⊆ G.centers 0 := by
    rw [G.centers_zero]
    exact neighborhood_subset_corners G.grid.divides ha
  have hs' (x) : (G.cleared s t hu f).avg (emptyOp x) ≤ f.avg (emptyOp x) := by
    rw [cleared,Strip.empty_eq]
    exact mul_le_of_le_one_left (avg_empty f x)
      (by linarith only [Real.sin_sq_add_cos_sq ((pad (G.lowSide s t) hu).θ x),
        sq_nonneg (Real.sin ((pad (G.lowSide s t) hu).θ x))])
  have hi : occupation d (enlarged d L G.q a) Y ≤
      (2:ℝ)^d.toNat * ∑ x, G.fraction T x * f.avg (emptyOp x) := by
    rw [← shadow_occ,← Outside.sum_siteOccupation_eq,Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (enlarged d L G.q a)) (fun x _ _ => mul_nonneg (by positivity)
        (mul_nonneg (G.fraction_mem hT x).1 (avg_empty _ _))))
    refine Finset.sum_le_sum fun x hx => ?_
    have hz := G.foot_center x
    rw [G.centers_zero] at hz
    have hm : G.foot x ∈ T :=
      (mem_neighborhood_iff G.grid.positive G.grid.divides ha hz).mpr
        (by rw [one_mul]; exact G.enlarged_foot hx)
    have hlo : 1 / (2:ℝ)^d.toNat ≤ G.fraction T x :=
      (G.grid.onCube _ hz _ (mem_cube_cornerOf G.grid.divides x)).trans
        (Finset.single_le_sum (f := fun z => G.grid.χ z x ^ 2) (fun _ _ => sq_nonneg _) hm)
    have hl : 1 ≤ (2:ℝ)^d.toNat * G.fraction T x :=
      by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hlo
    rw [← mul_assoc]
    exact (vacancy_shadow hP hg x).trans_le ((hs' x).trans
      (le_mul_of_one_le_left (avg_empty _ _) hl))
  have he := mul_le_mul_of_nonneg_left (G.weighted_band hu hb hs ho hn hr hM ha h₁ h₂)
    (by positivity : 0 ≤ (2:ℝ)^d.toNat)
  refine (hi.trans he).trans_eq ?_
  have hY : nsq Y = 1 := projected_unit (g := g) (d := d) hg.sq_one _
  rw [G.exchange_width hu,hY,mul_one,extra,show (6:ℝ)^d.toNat =
    2^d.toNat * 3^d.toNat by rw [← mul_pow]; norm_num]
  ring

end ExactHubbard.Layout
