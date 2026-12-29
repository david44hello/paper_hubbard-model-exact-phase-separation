-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ActiveZone
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {T : Region d L}
    {U b c₅ : ℝ} {g : TJConf (V d L) → ℝ} {ψ : Vec d L}
    {P : Recorded d L n} {f : Ensemble d L}

lemma vacancy_shadow (h : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (x : V d L) :
    Exclusion.siteWt (normShadow (projectedFamily (numbered P) g)) x = f.avg (emptyOp x) := by
  rw [← vacancy_register h hg]
  unfold Exclusion.siteWt
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · simp only [hx,ite_true,normShadow,norm_norm,PiLp.norm_sq_eq_of_L2]
    rfl
  simp [hx]

lemma shadow_cube (h : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (a : V d L) (J : ℝ) :
    let F := normShadow (projectedFamily (numbered P) g)
    (∑ η, G.grid.occ J a (holes η) * ‖F η‖^2) =
      (∑ x, G.grid.χ a x ^ 2 * f.avg (emptyOp x)) /
        (rhoStarConst d * WeakExchange.width d J G.q ^ d.toNat) := by
  intro F
  simp_rw [WeakExchange.Grid.occ,div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [← vacancy_shadow h hg]
  change _ = ∑ x, G.grid.χ a x ^ 2 * Exclusion.siteWt F x
  unfold Exclusion.siteWt blockCount
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_mul]
  simp only [holes,mul_ite,mul_zero,Finset.sum_filter]

theorem cube_weight (h : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (T : Region d L) (J : ℝ) :
    Outside.cubeWeight G.grid J (normShadow (projectedFamily (numbered P) g)) T =
      T.card + (∑ x, G.fraction T x * f.avg (emptyOp x)) /
        (rhoStarConst d * WeakExchange.width d J G.q ^ d.toNat) := by
  simp only [Outside.cubeWeight,shadow_nsq,projected_unit (g := g) (d := d) hg.sq_one,
    G.shadow_cube h hg,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  simp only [fraction,Finset.sum_mul]
  rw [Finset.sum_comm (s := T)]

lemma weighted_empty (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (t : Draw d G.q) (ht : T ⊆ G.collar s r) (hr : r+1 ≤ G.M) :
    let f := Pure (d := d) ψ hn
    let F := G.cleared s t hu f
    ∑ x, G.fraction T x * F.avg (emptyOp x) ≤
      countFactor d G.M (G.scale U 0) * G.payment U s ψ + f.avg (localDoublons (G.nearSites s)) := by
  intro f F
  have hT := ht.trans (show G.collar s r ⊆ G.centers 0 from Finset.filter_subset _ _)
  have he : (∑ x, G.fraction T x * F.avg (emptyOp x)) ≤
      ∑ x, G.fraction T x * f.avg (emptyOp x) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (G.fraction_mem hT x).1
    unfold F cleared
    rw [Strip.empty_eq]
    exact mul_le_of_le_one_left (avg_empty f x)
      (by linarith only [Real.sin_sq_add_cos_sq ((pad (G.lowSide s t) hu).θ x),
        sq_nonneg (Real.sin ((pad (G.lowSide s t) hu).θ x))])
  have hd : (∑ x, G.fraction T x * f.avg (doubleOp x)) ≤ f.avg (localDoublons (G.nearSites s)) := by
    rw [localDoublons,avg_sum,← Finset.sum_subset (Finset.subset_univ (G.nearSites s))
      (f := fun x => G.fraction T x * f.avg (doubleOp x))
      (fun x _ hx => by rw [not_ne_iff.mp (mt (G.near_support ht hr) hx),zero_mul])]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (avg_double f x) (G.fraction_mem hT x).2
  have hh := G.collar_charge hu hb hs ho (ht.trans (G.collar_mono s (by omega))) (by omega)
  rw [← G.mean_fraction hn] at hh
  simp only [mul_sub,Finset.sum_sub_distrib] at hh
  dsimp only [f,F] at he hd ⊢
  linarith only [he,hd,hh]

def activeFactor (d : Dim) (M : ℕ) := 5 * collarFactor d M + 1

theorem active_weight (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (t : Draw d G.q) (ht : T ⊆ G.collar s r) (hr : r+1 ≤ G.M)
    (hP : (G.cleared s t hu (Pure (d := d) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    let Y := normShadow (projectedFamily (numbered P) g)
    let N := rhoStarConst d * G.scale U 0 ^ d.toNat
    Outside.cubeWeight G.grid (exchangeJ U) Y T ≤
      activeFactor d G.M * G.payment U s ψ +
        (Pure (d := d) ψ hn).avg (localDoublons (G.nearSites s)) / N := by
  intro Y N
  have hp : 0 < N := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (G.positive_scale hu 0) _)
  have he : WeakExchange.width d (exchangeJ U) G.q = G.scale U 0 := by
    rw [G.scale_base,WeakExchange.width,exchangeJ,div_div_eq_mul_div]
    congr 2
    ring
  have ha : (T.card:ℝ) ≤ collarFactor d G.M * G.payment U s ψ :=
    (Nat.cast_le.mpr (Finset.card_le_card (ht.trans (G.collar_mono s (by omega))))).trans
      (G.collar_card_price U s (by omega) hn)
  have hh := G.weighted_empty hu hb hs ho hn t ht hr
  unfold Y
  rw [G.cube_weight hP hg,he]
  refine (add_le_add ha (div_le_div_of_nonneg_right hh hp.le)).trans_eq ?_
  dsimp only [countFactor,activeFactor,N]
  rw [add_div, mul_assoc (rhoStarConst d * G.scale U 0 ^ d.toNat),mul_div_cancel_left₀ _ hp.ne']
  ring

end ExactHubbard.Layout
