-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpinTable
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette Absorb
open Outside (unifSiteLaw)
open WeakExchange.Geometry Layout
variable {α : Type} [Fintype α] {q p : ℕ} {R w μ δ τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Outside (lossRegion cells_large_subset_thicken)
namespace SpinRow
variable (e : SpinRow d L) (D : WeakExchange.Grid d L q) {a : Sites d L}

lemma count_loss (hR : 0 < R) (hw : 0 < w) (ha : a ∈ corners d L q) (Z : Region d L) :
    let x := cubeOcc e.raw D R a
    let y := cubeOcc (e.cut Z) D R a
    y ≤ x ∧ rhoStarConst d * ((q:ℝ)/R)^d.toNat * (x-y) ≤ e.loss Z (lossRegion d L q R w a) := by
  let S := e.low ∩ Z
  let B := lossRegion d L q R w a
  let m (x : Sites d L) := ∑ i : Fin 2, (e.raw.Γ (x,i) (x,i)).re
  have hs (x) (hx : D.χ a x ≠ 0) : x ∈ B := by
    obtain ⟨y,hy,hxy⟩ := D.support a ha x hx
    have hc := Outside.siteCorner_mem_corners D.positive x
    have hxc := Outside.mem_cube_siteCorner D.positive x
    have hca := torusMaxDist_corners_le_of_mem_cube (m := 1) D.positive D.divides
      hc ha hxc hy (by omega)
    exact Crude.self_subset_thicken (by positivity) _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨hc,by simpa using hca⟩,hxc⟩)
  have he : weightedTrace e.raw (fun x => D.χ a x ^ 2) -
      weightedTrace (e.cut Z) (fun x => D.χ a x ^ 2) =
      ∑ x ∈ B \ S, D.χ a x ^ 2 * m x := by
    unfold weightedTrace cut
    rw [WeakExchange.Pair.restrictSupport_Γ,← Finset.sum_sub_distrib,
      ← Finset.univ_inter (B \ S),← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : D.χ a x = 0
    · simp [hx]
    by_cases h : x ∈ S
    · simp [S] at h
      simp [S,WeakExchange.Pair.block,h.1,h.2]
    · by_cases hx' : x ∈ e.low
      · have hz : x ∉ Z := fun hz => h (Finset.mem_inter.mpr ⟨hx',hz⟩)
        simp [m,S,WeakExchange.Pair.block,hs x hx,hz]
      simp [m,S,WeakExchange.Pair.block,hs x hx,hx']
  have hq := D.positive
  have hm := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (show 0 < (q:ℝ)/R by positivity) d.toNat)
  dsimp only [cubeOcc]
  rw [← sub_div,mul_div_cancel₀ _ hm.ne',he]
  refine ⟨div_le_div_of_nonneg_right (sub_nonneg.mp (he.trans_ge
    (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (site_diag_nonneg e.raw x)))) hm.le,?_⟩
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (site_diag_nonneg e.raw x) ?_
  have h := D.range a ha x
  nlinarith [h.1,h.2]

lemma bad_loss (hR : 0 < R) (hw : 0 < w) (hwr : 1 ≤ w*R) (hη : 0 < η)
    (K : Cells d L R w) (Y Z : Region d L) (hY : thicken d (21*w*R) Y ⊆ Z) :
    e.bad K η Y ≤ K.badCharge η (e.cut Z) Y +
      (360:ℝ)^d.toNat * Outside.cellBadConst d w (2*η) * e.loss Z (thicken d (21*w*R) Y) := by
  have he := untruncBadCharge_pointwise_le hR hw hwr (by positivity : 0 < 2*η)
    K (e.low ∩ Z) Y e.raw e.full
  dsimp only at he
  rw [show 2*η/2 = η by ring] at he
  refine le_trans (le_of_eq ?_) he
  unfold bad WeakExchange.Cells.rawBadCharge Outside.untruncBadCharge
  refine Finset.sum_congr rfl fun c hc => ?_
  have hz := (cells_large_subset_thicken hw hR K hc).trans hY
  have h₁ : K.large c ∩ (e.low ∩ Z) = K.large c ∩ e.low := by
    ext x; simp only [Finset.mem_inter]; exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hz h.1⟩⟩
  have h₂ : K.large c \ (e.low ∩ Z) = K.large c \ e.low := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_inter]; grind
  simp only [WeakExchange.Pair.badAt,WeakExchange.Pair.emptyAt,WeakExchange.Pair.fullAt,
    Outside.untruncBad,Outside.untruncEmpty,Outside.untruncFull,h₁,h₂]
  congr 1
end SpinRow

end ExactHubbard.Coherent
