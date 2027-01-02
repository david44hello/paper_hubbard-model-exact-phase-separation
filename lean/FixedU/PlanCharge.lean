-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LevelBudget
public import FixedU.Reach
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.PlanState
namespace Budget
variable {d : Dim} {L q M k : ℕ} [NeZero L] {J b C₀ ε c : ℝ} {Z : Perturbation d}

omit [NeZero L] in
lemma base_total {a : Sites d L} (f : ReadStep d L → ℝ) (b s : ℝ)
    (hw : f (.block 0 a) ≤ (4 * slopeFactor d / (b/8)^2) / s^2)
    (hm : f (.mix a) ≤ slopeFactor d * (16/b)^2 / s^2)
    (hv : f (.occ a) ≤ occFactor d / s^2)
    (hh : f (.high a) ≤ slopeFactor d * 4^2 / s^2) :
    ∑ t ∈ baseSteps a, f t ≤ baseFactor d b / s^2 := by
  simp [baseSteps]
  unfold baseFactor fineFactor
  exact (add_le_add hw (add_le_add hm (add_le_add hv hh))).trans_eq (by ring)

lemma mix_eq (Z : Perturbation d) (D : Grid d L q) (J b : ℝ) (X : SetOfSites d L) (a : V d L) :
    zStep Z D J b X (.mix a) =
      4 * polaronR d (4/J)^2 * totalPrice Z X (fun Y => mixAngle b (D.occ J a Y)) := by
  unfold zStep
  refine congrArg (fun f => 4 * polaronR d (4/J)^2 * totalPrice Z X f) ?_
  funext Y
  rw [Grid.stepAngle]

lemma high_eq (Z : Perturbation d) (D : Grid d L q) (J b : ℝ) (X : SetOfSites d L) (a : V d L) :
    zStep Z D J b X (.high a) =
      4 * polaronR d (4/J)^2 * totalPrice Z X (fun Y => highAngle (D.occ J a Y)) := by
  unfold zStep
  refine congrArg (fun f => 4 * polaronR d (4/J)^2 * totalPrice Z X f) ?_
  funext Y
  rw [Grid.stepAngle]

theorem prices (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hd : q ∣ L) (h2 : 2*q ≤ L) (hs : 1 ≤ width d J q)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8*24 ≤ rhoStarConst d * width d J q)
    (hsm : Small d J C₀ ε q Z.range) (X : SetOfSites d L) :
    let D := symGrid d L q hd h2
    Prices D J b X (zStep Z D J b X) := by
  intro D
  have hblock := @block_price d L q _ J b C₀ ε Z hA hL ht hj hc he hd h2 hs hb hb' hsize hsm X
  refine ⟨zStep_nonneg _ _ _ _ _, fun _ hdiv _ ha => hblock hdiv ha,?_⟩
  intro a ha
  let s := width d J q
  have hw : zStep Z D J b X (.block 0 a) ≤ (4 * slopeFactor d / (b/8)^2) / s^2 := by
    refine (hblock (j := 0) (by simpa using hd) (a := a) (by simpa using ha)).trans ?_
    split
    · exact base_window_bound d hs b
    · have := slopeFactor_pos d
      positivity
  apply base_total _ _ _ hw
  · rw [mix_eq]
    exact fine_price hA hL ht hj hc he hd h2 hs hsm X a
      (by positivity : 0 ≤ 16/b) (mixAngle_localSlope hb)
  · exact occ_price hA hL ht hj hc he hd h2 hs hsm X a b
  · rw [high_eq]
    exact fine_price hA hL ht hj hc he hd h2 hs hsm X a
      (by norm_num : (0:ℝ) ≤ 4) highAngle_localSlope

theorem z_path (hA : Z.Admissible J C₀ ε) (hZ : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hsmall : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    (hsm : Small d J C₀ ε q Z.range) :
    PathEstimate Z (symGrid d L q hL h2q) J b (2*readPayment d J c q)
      (2*readError d J b q k) M k := by
  intro e hel X hne
  let D := symGrid d L q hL h2q
  let R := polaronR d (4/J)
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hp := prices hA hZ ht hJ hc he hL h2q (by linarith [hsmall.1]) hb hb' hsmall.2.1 hsm X
  obtain ⟨_,hcl,hnd,hval,hfit⟩ := D.planTree_invariant (J := J) hb M k e hel
  have hq : 4 ≤ q := by
    have h1 := (le_div_iff₀ hr).mp hsmall.1
    exact_mod_cast (show (4:ℝ) ≤ q by linarith)
  have hsum : 4*R^2 * pathExtra Z e X =
      ∑ t ∈ (e.2.2.map Prod.fst).toFinset, zStep Z D J b X t := by
    rw [List.sum_toFinset _ hnd, List.map_map, pathExtra, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p h => ?_
    simp only [Function.comp_apply,zStep,(hval p h).1,R]
  have hcover := Budget.cover_charge hL h2q hk hJ hR hb hb' hsmall hcl (hfit X hne) hp
  have hpath := path_charge hL h2q hk hJ hR hb hb' hsmall hm hel hne
  have hz := hsum.le.trans ((charge_support hp.nonneg (S := (e.2.2.map Prod.fst).toFinset)
    (T := e.2.1.cover q M k b) (by
      intro t ht' hcost
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht')
      exact Budget.cover_step hA hZ ht hsm.reach hL h2q hq (hfit X hne) hm _
        (hval p hp').2.2 hcost)).trans hcover)
  rw [path_split]
  apply le_of_mul_le_mul_left _ (show 0 < 2*R^2 by positivity)
  have hsum' := add_le_add hpath hz
  refine le_trans (le_of_eq ?_) (hsum'.trans (le_of_eq ?_))
  · unfold R; ring
  · unfold readPayment readError R
    have := zero_lt_one.trans_le hR
    field_simp
    ring

theorem plan_charge (hA : Z.Admissible J C₀ ε) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hsmall : smallCharges d b c (width d J q) M) (hm : 1 ≤ M)
    (hsm : Small d J C₀ ε q Z.range) (m : ℝ) :
    PlanCharge Z J b m (2*readPayment d J c q) q M (fun k => 2*readError d J b q k) := by
  intro k
  filter_upwards [eventually_gt_atTop (2*Z.range)] with L hl
  intro inst ht hd h2 hk
  exact chain_at Z _ _ _ _ _ _ _ _ ht (z_path hA hl ht hc he hd h2 hk hJ hR hb hb' hsmall hm hsm)

end Budget

end FixedU
