-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerPayment
public import ExactHubbard.PaymentCover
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
variable {a z : Sites .d3 L} {U c₅ C : ℝ} {ψ : Vec .d3 L} {π : Law (Region .d3 L)}

abbrev lit (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d3 L) :=
  Heat.hotCubesAt .d3 L G.q G.M R C₂ (G.phase s .full) F r

abbrev halo (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d3 L) :=
  Heat.hotZone .d3 L G.q G.M R C₂ (G.phase s .full) F r

def allocation (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d3 L) (a : Sites .d3 L) :=
  (if a ∈ G.lit s r R C₂ F then Heat.fiveEnergy .d3 R G.q F a else 0) +
    (if a ∈ G.halo s r R C₂ F then ((G.q:ℝ)/R)^3 else 0)

lemma allocation_nn (s : G.Record) (r : ℕ) (hR : 0 < R) (C₂ : ℝ) (F : Heat.Family ι .d3 L)
    (a : Sites .d3 L) : 0 ≤ G.allocation s r R C₂ F a := by
  unfold allocation
  exact add_nonneg (ite_nonneg (Heat.fiveEnergy_nonneg _ _ _ _) le_rfl)
    (ite_nonneg (by positivity) le_rfl)

lemma allocation_sum (s : G.Record) (r : ℕ) (hR : 0 < R) (h₂ : 1 ≤ C₂)
    (hn : nsq F = 1) :
    (∑ a ∈ corners .d3 L G.q, G.allocation s r R C₂ F a) ≤
      333000 * heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F := by
  let A := G.lit s r R C₂ F
  let B := G.halo s r R C₂ F
  let E := ∑ a ∈ A, Heat.fiveEnergy .d3 R G.q F a
  have ha : A ⊆ corners .d3 L G.q := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hb : B ⊆ corners .d3 L G.q := G.heat_subset s r R C₂ F
  have hc : (B.card:ℝ) ≤ A.card * (11:ℝ)^3 := by
    have he : B.card ≤ A.card * 11^3 := by
      refine Finset.card_biUnion_le.trans ?_
      simpa [Dim.toNat] using Finset.sum_le_sum (s := A) fun Q _ =>
        neighborhood_card (d := .d3) (L := L) (q := G.q) (r := 5) Q
    exact_mod_cast he
  have hk : (A.card:ℝ) * ((G.q:ℝ)/R)^3 ≤ E := by
    have h : ∑ _a ∈ A, ((G.q:ℝ)/R)^3 ≤ E := by
      refine Finset.sum_le_sum fun a ha' => ?_
      have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2.2
      rw [hn,mul_one] at h'
      exact (le_mul_of_one_le_left (by positivity) h₂).trans h'
    rwa [Finset.sum_const,nsmul_eq_mul] at h
  have he : heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F = 1/250*E := by
    unfold heatPayment
    norm_num [Dim.toNat]; rfl
  rw [he]
  dsimp only [A] at ha
  dsimp only [B] at hb
  simp only [allocation,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr ha,Finset.inter_eq_right.mpr hb,Finset.sum_const,nsmul_eq_mul]
  change E + (B.card:ℝ) * ((G.q:ℝ)/R)^3 ≤ _
  linarith only [hk,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((G.q:ℝ)/R)^3)]

lemma low_energy (hrM : r+10 ≤ G.M) (hn : nsq F = 1)
    (ha : a ∈ corners .d3 L G.q) (hc : G.closeToEdge s .full (r-8) a)
    (h : a ∉ G.lit s r R C₂ F) :
    Heat.fiveEnergy .d3 R G.q F a ≤ C₂ * ((G.q:ℝ)/R)^3 := by
  by_contra! he
  refine h (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,withinDist_mono (by omega) hc,?_⟩,hc⟩)
  rw [hn,mul_one]
  exact he.le

lemma outside_lit (h : a ∉ G.halo s r R C₂ F) : a ∉ G.lit s r R C₂ F :=
  fun hx => h (Finset.mem_biUnion.mpr ⟨a,hx,Absorb.mem_neighborhood_self G.q 5 a⟩)

lemma charged_close (ha : a ∈ G.contour s) : G.closeToEdge s .full 1 a := by
  obtain ⟨hc,hh⟩ := Finset.mem_filter.mp ha
  rw [G.centers_zero] at hc
  by_cases hk : G.kind s a = .full
  · rcases hh with h|⟨z,hz,hd,he⟩
    · rw [hk] at h; contradiction
    rw [G.centers_zero] at hz
    refine ⟨z,hz,?_,by simpa using hd⟩
    rw [G.rich_phase]
    simp [hk] at he
    simp [he]
  exact withinDist_mono (by decide : 0 ≤ 1) ((withinDist_zero_iff hc).mpr
    (fun h => hk ((G.rich_phase s .full a).mp h)))

lemma allocation_large (ha : a ∈ G.halo s r R C₂ F) :
    ((G.q:ℝ)/R)^3 ≤ G.allocation s r R C₂ F a := by
  rw [allocation,ite_eq_left ha]
  exact le_add_of_nonneg_left (ite_nonneg (Heat.fiveEnergy_nonneg _ _ _ _) le_rfl)

end ExactHubbard.Layout
