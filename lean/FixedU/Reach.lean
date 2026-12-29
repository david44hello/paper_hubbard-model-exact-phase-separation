-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BlockBudget
public import WeakExchange.AbsorbDist
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.PlanState
namespace Budget

variable {d : Dim} {L q M k : ℕ} [NeZero L] {J b C₀ ε : ℝ} {Z : Perturbation d}

lemma near_walk {x y : V d L} (p : (torusGraph d.toNat L).Walk x y) :
    torusMaxDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hh := Whitney.torusMaxDist_triangle (d := d) x z y
    rw [Whitney.torusMaxDist_of_adj h] at hh
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma nearby (hA : Z.Admissible J C₀ ε) (hZ : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hr : 2 * Z.range ≤ q)
    (_hq4 : 4 ≤ q) (hL : q ∣ L) (h2q : 2 * q ≤ L)
    {a : Sites d L} (ha : a ∈ corners d L q) (g : ℝ → ℝ) (X : Finset (Sites d L))
    (hne : totalPrice Z X (g ∘ blockCount (gridCutoff d L q a)) ≠ 0) :
    ∃ c ∈ corners d L q, torusMaxDist c a ≤ q ∧ ¬ Disjoint (cube q c) X := by
  by_contra hn
  apply hne
  apply no_hole_price hA hZ ht
  rintro S hs ⟨y,hy,hχ⟩
  apply Finset.disjoint_left.mpr
  intro x hx hxs
  obtain ⟨p,hp⟩ := hs.2.exists_isPath ⟨x,hxs⟩ ⟨y,hy⟩
  let i : SimpleGraph.Hom ((torusGraph d.toNat L).induce (S : Set (V d L))) (torusGraph d.toNat L) :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  have hxy : torusMaxDist x y ≤ Z.range :=
    (near_walk (d := d) (p.map i)).trans (by
      rw [SimpleGraph.Walk.length_map]
      exact (show p.length ≤ S.card by simpa using hp.length_lt.le).trans hs.1)
  obtain ⟨z,hz,hzy⟩ := gridCutoff_support hL h2q a y hχ
  have hq := pos_of_dvd_torus hL
  let c : Sites d L := fun i => baseCorner1D q (x i)
  have hc : c ∈ corners d L q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
      (Finset.mem_filter.mp (baseCorner1D_mem (L := L) hq (x j)).1).2⟩
  have hxc : x ∈ cube q c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (baseCorner1D_mem (L := L) hq (x j)).2.2⟩
  apply hn
  refine ⟨c,hc,?_,Finset.not_disjoint_iff.mpr ⟨x,hxc,hx⟩⟩
  have hd := Whitney.torusMaxDist_triangle (d := d) x y z
  have hdist : torusMaxDist x z ≤ 1 * q := by omega
  simpa using Absorb.torusMaxDist_corners_le_of_mem_cube hq hL hc ha hxc hz hdist

/- The cover argument follows WeakExchange.StepCover and ActiveCost,
   Copyright (C) Dave Goel 2026--now. See LICENSE. The range
   estimate replaces the restriction to single nearest-neighbor hops. -/
lemma priced_active (hA : Z.Admissible J C₀ ε) (hZ : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hr : 2 * Z.range ≤ q) (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 4 ≤ q)
    {a : Sites d L} (ha : a ∈ corners d L q) {u : Sites d L → Kind} (hna : ¬ (u a).rich)
    {X : Finset (Sites d L)}
    (hfit : ∀ c ∈ corners d L q, (symGrid d L q hL h2q).fits J b (u c) c X)
    (g : ℝ → ℝ) (hne : totalPrice Z X (g ∘ blockCount (gridCutoff d L q a)) ≠ 0) (hm : 1 ≤ M) :
    a ∈ neighborsOfActive d L q M u := by
  obtain ⟨c,hc,hd,hn⟩ := nearby hA hZ ht hr hq hL h2q ha g X hne
  have hv : u c ≠ .void := fun he =>
    hn ((symGrid d L q hL h2q).void_empty hc (he ▸ hfit c hc))
  have hca : c ∈ active d L q M u :=
    Finset.mem_filter.mpr ⟨hc,hv,a,ha,hna,hd.trans (Nat.le_mul_of_pos_left q hm)⟩
  obtain ⟨k,hk,he⟩ := near_offset (r := 1) (pos_of_dvd_torus hL) hL ha hc (by
    simpa [near, torusMaxDist_comm a c] using hd)
  exact Finset.mem_biUnion.mpr ⟨c,hca,Finset.mem_image.mpr
    ⟨k, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hk i),he.symm⟩⟩

theorem cover_step (hA : Z.Admissible J C₀ ε) (hZ : 2 * Z.range < L)
    (htor : IsEvenTorusSize L) (hrange : 2 * Z.range ≤ q) (hL : q ∣ L) (h2q : 2*q ≤ L) (hq : 4 ≤ q)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hfit : (symGrid d L q hL h2q).stateFits J b k st X) (hm : 1 ≤ M)
    (t : ReadStep d L) (hv : st.ValidStep q M k b t)
    (hc : zStep Z (symGrid d L q hL h2q) J b X t ≠ 0) :
    t ∈ st.cover q M k b := by
  let D := symGrid d L q hL h2q
  have hf {a : Sites d L} (ha : a ∈ corners d L q) (hn : ¬ (st.u a).rich)
      (g : ℝ → ℝ) {z : ReadStep d L}
      (he : D.stepAngle J b z = fun Y => g (blockCount (gridCutoff d L q a) Y))
      (hz : zStep Z D J b X z ≠ 0) :
      a ∈ neighborsOfActive d L q M st.u := by
    apply priced_active hA hZ htor hrange hL h2q hq ha hn hfit.1 g _ hm
    intro hp
    apply hz
    rw [zStep, he]
    exact mul_eq_zero_of_right _ hp
  let B := rhoStarConst d * width d J q ^ d.toNat
  cases t with
  | block j a =>
    cases j with
    | succ j =>
      obtain ⟨hle,ha,_,ht⟩ := hv
      by_cases h : j + 1 = k
      · exact st.cover_top h ha
      · exact st.cover_open (lt_of_le_of_ne hle h) (ht.resolve_left h)
    | zero =>
      obtain ⟨ha,_,ht⟩ := hv
      by_cases hk : k = 0
      · exact st.cover_top hk.symm (by simpa using ha)
      rcases ht.resolve_left hk with hp|hne
      · exact st.cover_open (Nat.pos_of_ne_zero hk) hp
      refine st.cover_base (a := a) ?_ (by simp [baseSteps])
      by_cases hr : (st.u a).rich
      · obtain ⟨c,hc',hn,hd⟩ := hne
        exact active_in_neighbors (Finset.mem_filter.mpr ⟨ha, by
          intro he; simp [he, Kind.rich] at hr, c,hc',hn, by
          rw [torusMaxDist_comm]; exact hd⟩)
      · refine hf ha hr (fun n => blockAngle b 0 (n/B)) (z := .block 0 a) ?_ hc
        funext Y
        rw [Grid.stepAngle, D.blockOcc_zero J ha]
        rfl
  | mix a =>
    obtain ⟨ha, hn⟩ := hv
    exact st.cover_base (hf ha hn (fun n => mixAngle b (n/B)) (z := .mix a) rfl hc)
      (by simp [baseSteps])
  | occ a =>
    obtain ⟨ha, hs⟩ := hv
    have hn : ¬ (st.u a).rich := by cases he : st.u a <;> simp [he, Kind.sparse, Kind.rich] at hs ⊢
    exact st.cover_base (hf ha hn occAngle (z := .occ a) rfl hc) (by simp [baseSteps])
  | high a =>
    obtain ⟨ha, hs⟩ := hv
    have hn : ¬ (st.u a).rich := by cases he : st.u a <;> simp [he, Kind.mixed, Kind.rich] at hs ⊢
    exact st.cover_base (hf ha hn (fun n => highAngle (n/B)) (z := .high a) rfl hc)
      (by simp [baseSteps])


end Budget

end FixedU
