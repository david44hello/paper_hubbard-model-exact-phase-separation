-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefPrices
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState SecondCrude.BV
namespace Marginal.RefCells
variable {d : Dim} {L q m l T k : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells d L R w} {S O : Region d L} {g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)} {z : Sites d L}

/- Based on the aligned tiling and trace estimates in [J]
SparseKeepHot, GlueAverageDefectCells and SecondCrudeBVLocal. -/
open GluePrice Outside


/-- Aligned cells refine the disjoint `q`-cube grid on the torus. -/
theorem box_subset_cube_of_meets (K : Cells d L R w)
    (hk : K.k ∣ q) (hoff : K.offset = 0) (hq : q ∣ L)
    (hz : z ∈ K.origins) {a : Sites d L} (ha : a ∈ corners d L q)
    (hmeet : (K.box z ∩ cube q a).Nonempty) :
    K.box z ⊆ cube q a := by
  have hzc : z ∈ corners d L K.k := by simpa [Cells.origins, hoff] using hz
  have hsub : K.box z ⊆ cube q (Whitney.cornerOf q z) :=
    Whitney.cube_sub_cube_cornerOf K.pos hk hq hzc
  obtain ⟨v, hv⟩ := hmeet
  obtain ⟨hvz, hva⟩ := Finset.mem_inter.mp hv
  have he : a = Whitney.cornerOf q z :=
    (Whitney.eq_cornerOf_of_mem_cube hq ha hva).trans
      (Whitney.eq_cornerOf_of_mem_cube hq (Whitney.cornerOf_mem_corners z) (hsub hvz)).symm
  rw [he]
  exact hsub


lemma full_trace (hR : 0 < R) (hη : 0 ≤ η) {p : Pair d L} (hp : p.Ω = Finset.univ)
    {A B Ω : Region d L} (ha : A ⊆ B) (hb : untruncFull R η Ω p B) :
    p.localTrace A ≤ rhoStarConst d * vol d R A + η := by
  have hu : p.full R η B := ⟨by
    rw [hp,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ B)]
    simpa using hη,hb.2⟩
  have h := (abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR ha hu
    (g := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl))).2
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [div_mul_eq_mul_div,mul_div_assoc] at h
  exact (sub_le_iff_le_add'.mp h)

lemma box_account (K : Cells d L R w) (hR : 0 < R) (hw : 0 < w) (hη : 0 ≤ η)
    (p : Pair d L) (hp : p.Ω = Finset.univ) (Ω : Region d L) (z : Sites d L) :
    p.localTrace (K.box z) +
      rhoStarConst d * (if untruncEmpty R η Ω p (K.large z)
        then vol d R (K.box z) else 0) ≤
    rhoStarConst d * vol d R (K.box z) + η +
      (if untruncBad R η Ω p (K.large z) then 1 + p.localTrace (K.large z) else 0) := by
  have hsub := K.box_subset_large hR hw z
  have hle := p.localTrace_mono hsub
  by_cases he : untruncEmpty R η Ω p (K.large z)
  · rw [ite_eq_left he,ite_eq_right (show ¬ untruncBad R η Ω p (K.large z) from fun h => h.2 he)]
    linarith [he.2]
  rw [ite_eq_right he,mul_zero,add_zero]
  by_cases hf : untruncFull R η Ω p (K.large z)
  · rw [ite_eq_right (show ¬ untruncBad R η Ω p (K.large z) from fun h => h.1 hf),add_zero]
    exact full_trace hR hη hp hsub hf
  rw [ite_eq_left (show untruncBad R η Ω p (K.large z) from ⟨hf,he⟩)]
  have h0 : 0 ≤ rhoStarConst d * vol d R (K.box z) :=
    mul_nonneg (Sec1.rhoStarConst_pos _).le (by unfold vol; positivity)
  linarith


/-- Grid alignment gives an exact tiling even when the enlargement
wraps around the torus. -/
lemma tile_enlarged (K : Cells d L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hd : q ∣ L) (z : Sites d L) :
    (K.inside (enlarged d L q z)).biUnion K.box = enlarged d L q z := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ha).2 hx
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := Finset.mem_biUnion.mp hx
    have hu : x ∈ K.origins.biUnion K.box := by rw [K.origins_biUnion_univ]; simp
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hu
    have hsub := box_subset_cube_of_meets K hk hoff hd ha
      (Finset.mem_filter.mp hc).1 ⟨x,Finset.mem_inter.mpr ⟨hxa,hxc⟩⟩
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,
      hsub.trans (Finset.subset_biUnion_of_mem (cube q) hc)⟩,hxa⟩

/-- Local version of the full-zone empty-cell accounting. The number of
inside cells is bounded by their volume because each has volume at least one. -/
lemma local_account (K : Cells d L R w) (hr : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    {Y : Region d L} (htile : (K.inside Y).biUnion K.box = Y)
    (p : Pair d L) (hp : p.Ω = Finset.univ) (Ω : Region d L) :
    p.localTrace Y + rhoStarConst d * K.rawEmptyVolume η p Ω Y ≤
      (rhoStarConst d + η) * vol d R Y + K.rawBadCharge η p Ω Y := by
  have hdis : (K.inside Y : Set (Sites d L)).PairwiseDisjoint K.box := by
    intro a ha b hb hne
    exact K.origins_pairwiseDisjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne
  have htr : (∑ a ∈ K.inside Y, p.localTrace (K.box a)) = p.localTrace Y := by
    unfold Pair.localTrace
    rw [← Finset.sum_biUnion hdis, htile]
  have hv : (∑ a ∈ K.inside Y, vol d R (K.box a)) = vol d R Y := by
    simp only [vol, ← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdis, htile]
  have hcard : ((K.inside Y).card:ℝ) ≤ vol d R Y := by
    have hh : R ≤ K.k := by nlinarith [K.size.1]
    rw [← hv]
    calc
      _ = ∑ _a ∈ K.inside Y, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
        rw [vol, Cells.box, GluePrice.card_cube_eq' (d := d) (Nat.le_of_dvd (NeZero.pos L) K.divides),
          Nat.cast_pow, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hr.le hh _
  have h := Finset.sum_le_sum (s := K.inside Y) fun a _ =>
    box_account K hr (by linarith) hη p hp Ω a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htr,
    ← Finset.mul_sum, ← Finset.mul_sum, hv, Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans (add_le_add_left ?_ _)
  rw [add_mul, mul_comm η]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hcard hη) _

end Marginal.RefCells

end FixedU
