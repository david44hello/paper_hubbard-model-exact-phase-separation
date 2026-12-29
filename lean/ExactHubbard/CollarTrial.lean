-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Profile
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}

def keptPair (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d3 L)
    (T : SpinTable .d3 L) (Y : Region .d3 L) (i : Fin T.n) :=
  Exterior.kept G.q (Heat.hotCore .d3 L G.q G.M R C₂ (G.phase s .full) F r) ((T.row i).cut Y)

set_option maxHeartbeats 900000 in
theorem collar_trial :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
      {ι : Type} [Fintype ι] (F : Heat.Family ι .d3 L) (t : Draw .d3 G.q)
      {R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
      {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ} (π : Law (Region .d3 L)),
    0 < R → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → δ₁ ≤ b →
    0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ G.M →
    (∀ a, 0 ≤ β a) → G.BoundaryFull s r b R T →
    G.TraceBounds s t T D F (C₂+1) η δ₁ δ₂ β →
    let Z := (G.lowSide s t)ᶜ
    let P := G.keptPair s r R C₂ F T Z
    let g := G.profile D W η C₂ F β T Z
    (∀ i, WeakExchange.Pair.Replacement W D μ η C₁ C₂ Cw ε ξ G.q (G.dense s r)
      π.complRegion (P i)) →
    Price W π T.ν P R μ ε ξ
      (collarPayment .d3 ((G.q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^Dim.d3.toNat+Cw)
        (G.boundarySet s r) g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := one_collar .d3
  refine ⟨B,C,hB,hC,?_⟩
  intro L r _ G s ι _ F t R w b μ η δ₁ δ₂ C₂ C₁ Cw ξ ε D W T β π
    hR hw h42 hb hη he hδ h₁ hwc hε hr hrM hβ hfull htrace Z P g hrep
  let γ := G.physicalFee R C₂ F β
  let O := G.dense s r
  let S := G.boundarySet s r
  let q := G.q
  let u := (q:ℝ)/R
  let v (i : Fin T.n) := (T.row i).cut Z
  let loss (i : Fin T.n) (a : Sites .d3 L) :=
    cubeOcc (T.row i).raw G.grid R a - cubeOcc (v i) G.grid R a
  have hw' := zero_lt_one.trans_le hw
  have hw3 : w ≤ 3*u := by
    have h : 42*w ≤ u := (le_div_iff₀ hR).mpr h42
    linarith only [h,hw]
  have hn (a) : 0 ≤ γ a := G.fee_nonneg hβ C₂ R F a
  have heq (a) (ha : a ∈ S) (i : Fin T.n) :=
    Heat.boundary_invariant (M := G.M) (C₂ := C₂) (f := F) G.grid hr hR hw' h42 ha D W η (v i)
  have hfit (i) (hi : 0 < T.ν.weight i) (a) (ha : a ∈ S) :
      0 ≤ loss i a ∧ 1-b-loss i a ≤ (P i).cubeOcc G.grid R a := by
    have hc := collarBoundary_subset_corners G.grid.divides O ha
    refine ⟨sub_nonneg.mpr ((T.row i).count_loss G.grid hR hw' hc Z).1,?_⟩
    have h' : cubeOcc (P i) G.grid R a = cubeOcc (v i) G.grid R a := (heq a ha i).1
    change 1-b-(cubeOcc (T.row i).raw G.grid R a - cubeOcc (v i) G.grid R a) ≤
      cubeOcc (P i) G.grid R a
    rw [h']
    linarith only [hfull i hi a ha]
  have hmean (a) (ha : a ∈ S) (hγ : γ a < u^Dim.d3.toNat) :
      T.ν.mean (fun i => loss i a) ≤ b := by
    obtain ⟨hc,hk⟩ := G.boundary_is_full hr hrM ha
    have hh := G.full_close (Finset.mem_filter.mp hc).1 hk
    have hK : Heat.fiveEnergy .d3 R G.q F a ≤ (C₂+1)*((G.q:ℝ)/R)^3 := by
      unfold γ physicalFee u q at hγ
      change _ < ((G.q:ℝ)/R)^3 at hγ
      linarith only [hγ,hβ a,le_max_right 0
        (Heat.fiveEnergy .d3 R G.q F a - C₂*((G.q:ℝ)/R)^3)]
    exact (htrace a (G.collar_subset s hc) hh hK).1.trans hδ
  obtain ⟨z,hz,_,hprice⟩ := hmain T.ν G.grid D W P b μ η C₁ C₂ Cw ε ξ γ loss O π.complRegion
    hR hw hw3 hb hη he h₁ hwc hε hn hrep hfit hmean
  have heqg (a) (ha : a ∈ S) : D.pairedCharge W T.ν P η C₂ G.q γ a = g a := by
    unfold g profile Cells.pairedCharge
    refine congrArg₂ (· + ·) rfl ?_
    exact congrArg T.ν.mean (funext fun i => congrArg₂ min (heq a ha i).2 rfl)
  have heqpay : collarPayment .d3 u w b (C₁*(1+B)) (C₁*C*3^Dim.d3.toNat+Cw) S
      (D.pairedCharge W T.ν P η C₂ G.q γ) =
      collarPayment .d3 u w b (C₁*(1+B)) (C₁*C*3^Dim.d3.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  refine ⟨fun i I => z i Iᶜ,fun i _ I hI => (hz i Iᶜ (by simpa [Law.complRegion] using hI)).1,?_⟩
  rw [Exterior.swap,Exterior.swap T.ν π.complRegion] at hprice
  unfold u q S boundarySet collarBoundary at heqpay
  unfold neighborCover O at hprice
  rw [Law.mean_complRegion,Law.mean_complRegion,heqpay,add_right_comm] at hprice
  exact hprice

end ExactHubbard.Layout
