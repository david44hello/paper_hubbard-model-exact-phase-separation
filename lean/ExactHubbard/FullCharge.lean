-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FullCubes
public import ExactHubbard.LeafAverage
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
variable {U b c₅ : ℝ} {X : Occupation d L} {s : G.Record}

lemma margin_gap (i : ℕ) (hb : 0 < b) : mid b i + gap b i/6 ≤ 2*b := by
  have h₁ : prior b i ≤ 2*b := by
    rw [prior]
    split
    · linarith
    · rw [margin]
      linarith [show 0 ≤ (1/2:ℝ)^(i-1)*b by positivity]
  rw [mid,margin,gap,pow_add]
  linarith only [h₁,show 0 ≤ (1/2:ℝ)^i*b by positivity]

lemma full_angle (hb : 0 < b) (i : ℕ) {v : ℝ}
    (hm : G.readWeight U b c₅ i .full v ≠ 0) : 1 - 2*b ≤ v := by
  by_contra! hbad
  let r := max (1 - mid b i - v) (v - 2 - mid b i)
  have hd : 0 < gap b i := by unfold gap; positivity
  have h₁ : gap b i/6 < r := lt_of_lt_of_le
    (by linarith only [hbad,margin_gap i hb]) (le_max_left _ _)
  have ht : 0 ≤ G.steep U b c₅ i := Real.sqrt_nonneg _
  have hh : Real.pi/2 ≤ G.noise U b c₅ i *
      Real.exp (G.steep U b c₅ i * (r-gap b i/12)) := by
    rw [noise,mul_assoc,← Real.exp_add]
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_exp
    linarith only [mul_le_mul_of_nonneg_left h₁.le ht]
  apply hm
  change Real.cos (if r ≤ gap b i / 12 then G.noise U b c₅ i * (max 0 r / (gap b i/12)) else
    min (Real.pi/2) (G.noise U b c₅ i * Real.exp (G.steep U b c₅ i * (r-gap b i/12)))) = 0
  rw [ite_eq_right (by linarith),min_eq_left hh,Real.cos_pi_div_two]

lemma full_charge (hb : 0 < b) (hm : G.amplitude U b c₅ s X ≠ 0)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    (ht : G.tag s i a = .full) : 1 - 2*b ≤ G.u U X i a := by
  apply G.full_angle (U := U) (c₅ := c₅) hb i
  intro hz
  apply hm
  rw [tag,dite_eq_left hi] at ht
  unfold amplitude
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨i,by omega⟩ : Fin (G.k+1)))
  apply Finset.prod_eq_zero ha
  simpa only [ht] using hz

def cubeCharge (X : Occupation d L) (a : V d L) : ℝ :=
  ∑ x, G.grid.χ a x ^ 2 * missing (d := d) {x} X

lemma block_charge (hU : 0 < U) (hb : 0 < b) (hm : G.amplitude U b c₅ s X ≠ 0)
    {A : SetOfSites d L} (ha : A ∈ G.fullFamily s) :
    ∑ _a ∈ A, (1-2*b) * rhoStarConst d * G.scale U 0 ^ d.toNat ≤
      ∑ a ∈ A, G.cubeCharge X a := by
  obtain ⟨i,hi,a,hc,_,ht,rfl⟩ := (G.member_full s A).mp ha
  have hv := G.full_charge hb hm hi hc ht
  have hR := HubbardSurface.polaronR_pos d hU
  have hp : 0 < G.scale U i :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive _) G.grid.positive)) hR
  have hr := Sec1.rhoStarConst_pos d
  unfold u at hv
  rw [le_div_iff₀ (by positivity)] at hv
  simp only [χsq,Finset.sum_mul] at hv
  rw [Finset.sum_comm] at hv
  have hh : G.mult i * G.q ≤ L := Nat.le_of_dvd (NeZero.pos L) (G.level_fits hi)
  rw [Finset.sum_const,nsmul_eq_mul,baseSet,card_gridBox G.grid.positive hh]
  apply le_trans _ hv
  simp only [scale,sideAt,G.base,Nat.cast_mul,Nat.cast_pow,one_mul]
  exact le_of_eq (by rw [mul_div_assoc,mul_pow]; ring)

theorem total_full (hU : 0 < U) (hb : 0 < b) (hm : G.amplitude U b c₅ s X ≠ 0) :
    ∑ _a ∈ G.fullSet s, (1-2*b) * rhoStarConst d * G.scale U 0 ^ d.toNat ≤
      ∑ a ∈ G.fullSet s, G.cubeCharge X a := by
  obtain ⟨A,hs,hd,he⟩ := G.full_cover s
  rw [← he,Finset.sum_biUnion hd,Finset.sum_biUnion hd]
  exact Finset.sum_le_sum fun _ hx => G.block_charge hU hb hm (hs hx)

end Layout

end ExactHubbard
