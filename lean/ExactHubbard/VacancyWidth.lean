-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HeatPower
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
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ : ℝ} {a x : V d L} {ψ : Vec d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}

def relativeCount (U : ℝ) (a : V d L) (A : Region d L) :=
  blockCount (G.grid.χ a) A / (rhoStarConst d * G.scale U 0 ^ d.toNat)

def doubleFraction (U : ℝ) (a : V d L) (ψ : Vec d L) :=
  ∑ X, ‖ψ X‖^2 * G.relativeCount U a (FixedU.doublons (d := d) X)

lemma relative_nn (hu : 0 < U) (a : V d L) (A : Region d L) : 0 ≤ G.relativeCount U a A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (G.positive_scale hu _) _)).le

lemma double_nn (hu : 0 < U) (a : V d L) (ψ : Vec d L) : 0 ≤ G.doubleFraction U a ψ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (G.relative_nn hu _ _)

lemma occupancy_split (hu : 0 < U) (ha : a ∈ G.centers 0) (X : Occupation d L) :
    G.relativeCount U a (vacant (d := d) X) =
      G.u U X 0 a + G.relativeCount U a (FixedU.doublons (d := d) X) := by
  have hd := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (G.positive_scale hu 0) d.toNat)
  have he : G.u U X 0 a = G.cubeCharge X a / (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
    rw [G.charge_eq hu X ha,mul_div_cancel_left₀ _ hd.ne']
  rw [he,relativeCount,relativeCount,← add_div]
  congr 1
  simp only [blockCount,cubeCharge,vacant,FixedU.doublons,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [missing_site,Fin.sum_univ_two]
  by_cases h₀ : (x,(0:Fin 2)) ∈ X <;> by_cases h₁ : (x,(1:Fin 2)) ∈ X <;> simp [h₀,h₁]

lemma double_mean (U : ℝ) (a : V d L) (ψ : Vec d L) :
    G.doubleFraction U a ψ =
      (∑ x, G.grid.χ a x ^ 2 * expect (doubleOp x) ψ) /
        (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
  simp only [doubleFraction,relativeCount,blockCount,← mul_div_assoc,← Finset.sum_div,
    doubleOp_expect_eq (d := d),Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [FixedU.doublons,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and,mul_ite,mul_zero,
    mul_comm (‖ψ X‖^2)]

lemma double_fraction_budget (hu : 0 < U) (hn : ‖ψ‖ = 1)
    {T : Region d L} (ht : T ⊆ G.collar s r) (hr : r+1 ≤ G.M) :
    ∑ a ∈ T, G.doubleFraction U a ψ ≤
      (Pure (d := d) ψ hn).avg (localDoublons (G.nearSites s)) /
        (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
  let f := Pure (d := d) ψ hn
  have he (x : V d L) : expect (doubleOp x) ψ = f.avg (doubleOp x) :=
    (Fin.sum_univ_one fun _ => expect (doubleOp x) ψ).symm
  simp_rw [G.double_mean,he,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (mul_pos (Sec1.rhoStarConst_pos d)
    (pow_pos (G.positive_scale hu 0) _)).le
  change ∑ x, G.fraction T x * f.avg (doubleOp x) ≤ f.avg (localDoublons (G.nearSites s))
  rw [localDoublons,avg_sum,← Finset.sum_subset (Finset.subset_univ (G.nearSites s))
    (f := fun x => G.fraction T x * f.avg (doubleOp x))
    (fun x _ hx => by rw [not_ne_iff.mp (mt (G.near_support ht hr) hx),zero_mul])]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (avg_double f x)
    (G.fraction_mem (ht.trans (Finset.filter_subset _ _)) x).2

lemma contour_close (ha : a ∈ G.contour s) : G.closeToEdge s .void 1 a := by
  obtain ⟨hc,hh⟩ := Finset.mem_filter.mp ha
  rw [G.centers_zero] at hc
  by_cases hk : G.kind s a = .void
  · rcases hh with h|⟨z,hz,hd,he⟩
    · rw [hk] at h; contradiction
    rw [G.centers_zero] at hz
    refine ⟨z,hz,?_,by simpa using hd⟩
    rw [G.rich_phase]
    simp [hk] at he
    simp [he]
  exact withinDist_mono (by decide : 0 ≤ 1) ((withinDist_zero_iff hc).mpr
    (fun h => hk ((G.rich_phase s .void a).mp h)))

lemma away_from_pad (hu : 0 < U) (hbuf : buffer d U ≤ G.q)
    (t : Draw d G.q) (ha : a ∈ G.centers 0) (hc : G.closeToEdge s .void 1 a)
    (hx : G.grid.χ a x ≠ 0) : x ∉ (pad (G.lowSide s t) hu).S := by
  intro h
  obtain ⟨y,hy,hd⟩ := (around_iff (G.lowSide s t) x (m := 2*⌈polaronR d U⌉₊)).mp h
  have h₁ := withinDist_step (by simpa using G.chi_step ha hx :
    torusMaxDist a (G.foot x) ≤ 1*G.q) hc
  have h₂ := withinDist_step (G.foot_near (by unfold buffer at hbuf; omega :
    torusMaxDist x y ≤ 1*G.q)) h₁
  exact G.shift_away (r := 9) (k := .void) (s := s) t hy (withinDist_mono (by decide) h₂)

lemma unchanged_count (hu : 0 < U) (hbuf : buffer d U ≤ G.q)
    (t : Draw d G.q) (ha : a ∈ G.centers 0) (hc : G.closeToEdge s .void 1 a)
    (X Y : Region d L) (h : ∀ x ∉ (pad (G.lowSide s t) hu).S, x ∈ X ↔ x ∈ Y) :
    G.relativeCount U a X = G.relativeCount U a Y := by
  unfold relativeCount blockCount
  congr 1
  rw [← Finset.univ_inter X,← Finset.univ_inter Y,← Finset.sum_ite_mem,← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : G.grid.χ a x = 0
  · simp [hx]
  simp [h x (G.away_from_pad hu hbuf t ha hc hx)]

end ExactHubbard.Layout
