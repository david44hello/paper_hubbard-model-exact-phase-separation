-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Earlier
public import ExactHubbard.TripleBox
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s t : G.Record} {i : ℕ} {a : V d L} {U b : ℝ} {X : Occupation d L} {m : Mark}

lemma no_opening_three (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hz : G.pay U s X (G.triple i a) = 0)
    (hsol : G.solid s (G.triple i a) m) (hr : G.reached t) (ht : G.conforms t s)
    (hM : 20 ≤ G.M) (hm : G.k ≠ 0 → G.M+2 ≤ G.mult 1)
    (hquiet : ∀ j z, ¬ G.rule2 t j z)
    (hmax : ∀ j z, G.rule3 t j z → j ≤ i) :
    ¬ G.rule3 t i a := by
  rintro ⟨⟨hi,hp,ha,_,_⟩,_,hne⟩
  obtain ⟨x,hx',hcol⟩ := Finset.not_disjoint_iff.mp hne
  obtain ⟨_,y,hy,hd⟩ := Finset.mem_filter.mp hcol
  have hroom := G.level_room hi hp hm
  rw [Nat.add_mul,one_mul] at hroom
  have hd' : torusMaxDist y x ≤ G.M*G.q := by rwa [torusMaxDist_comm]
  have he (z : V d L) (hz' : z ∈ G.centers 0) (hzy : torusMaxDist z y ≤ G.q) :
      G.kind t z = markKind m := by
    have hcol' : z ∈ G.collar t G.M :=
      Finset.mem_filter.mpr ⟨hz',y,hy,hzy.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
    have hdist : torusMaxDist z x ≤ G.sideAt i := by
      have := Whitney.torusMaxDist_triangle z y x
      omega
    exact G.from_tip hs hx hu hb hi hz hsol hr ht hquiet hmax hcol'
      (G.near_triple hi ha hx' hz' hdist)
  obtain ⟨hy',hmix⟩ := Finset.mem_filter.mp hy
  have he' := he y hy' (by rw [Whitney.torusMaxDist_self]; omega)
  rcases hmix with hl|⟨z,hz',hzy,hcase⟩
  · rw [he'] at hl
    rcases hsol.1 with rfl|rfl <;> simp [markKind] at hl
  · rw [he',he z hz' (by rwa [torusMaxDist_comm])] at hcase
    rcases hcase with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁] at h₂

theorem contour_b (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hM : 20 ≤ G.M) (hm : G.k ≠ 0 → G.M+2 ≤ G.mult 1)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i) (he : G.expanded s i a) :
    1 ≤ G.pay U s X (G.triple i a) := by
  by_contra! h
  have hz := G.amount_zero h
  have hsolid : ∃ m, G.solid s (G.triple i a) m := by
    obtain ⟨n,o,hn,ho,hbox⟩ := G.triple_box hi ha
    rw [hbox] at hz ⊢
    rw [← G.centers_zero] at ho
    rcases G.solid_grid hn ho hz with hf|hl
    · exact ⟨.full,Or.inl rfl,hf⟩
    · exact ⟨.low,Or.inr rfl,hl⟩
  obtain ⟨m,hsol⟩ := hsolid
  obtain ⟨t,hr,ht,hn,_⟩ := G.opening (G.leaf_reached hs) hi ha he
  rcases hn with ⟨h₂,_⟩|⟨hq,h₃,hmax⟩
  · exact G.no_opening_two hs hx hu hb hz hsol ht h₂
  · exact G.no_opening_three hs hx hu hb hz hsol hr ht hM hm hq
      (fun j z hj => (hmax j z hj).elim le_of_lt (fun h => h.1.le)) h₃

theorem contours (d : Dim) : ContourLaw d := by
  refine ⟨1/8,contourRate d,2*3^d.toNat,by norm_num,rate_pos d,by positivity,?_⟩
  intro b hb U hu L inst _ G hM hmult s hs X hx
  have hU : 0 < U := by linarith
  exact ⟨fun _ hi _ ha ht => G.contour_a hs hx hU hb hi ha ht,
    fun _ hi _ ha he => G.contour_b hs hx hU hb hM hmult hi ha he,
    fun _ hr => G.collar_bound U s X hr⟩

end ExactHubbard.Layout

theorem ExactHubbard.lemma_4_1_proved : ExactHubbard.lemma_4_1 :=
  ExactHubbard.Layout.contours
