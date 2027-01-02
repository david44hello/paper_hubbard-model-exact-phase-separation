-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SurfaceData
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
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}
    {J : Replacements T} {Z : Region .d3 L}
variable {cost : Sites .d3 L → Fin T.n → ℝ}
    {K : Cells .d3 L (polaronR .d3 U) w}

lemma earning_location (ha : a ∈ G.earns s r) :
    a ∈ corners .d3 L G.q ∧ a ∈ G.collar s G.M ∧ G.kind s a = .full ∧
    G.closeToEdge s .full (r-9) a := by
  obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc,hk,he⟩ := mem_collar_iff.mp ha
  have hf := (G.rich_phase _ _ _).mp hk
  exact ⟨hc,(Finset.mem_filter.mp (G.in_band (by rwa [G.centers_zero]) hf he)).1,hf,hd⟩

lemma mean_price_le {n : ℕ} {u v : Fin n → ℝ} {ν : Law (Fin n)} {x : ℝ} (hx : 0 < x)
    (h : ∀ i, 0 < ν.weight i → x * u i ≤ v i) :
    ν.mean u ≤ ν.mean v / x := by
  rw [le_div_iff₀ hx,mul_comm,← Law.mean_scale]
  exact ν.mean_le h

namespace SurfaceData
variable {G}
    (h : G.SurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

lemma profile_cold (ha : a ∈ G.earns s r) (hn : a ∉ G.halo s r (polaronR .d3 U) C₂ F) :
    G.profile K W η C₂ F β T (G.lowSide s t)ᶜ a ≤
      2/c₀*T.ν.mean (cost a) + δ₂ := by
  let R := polaronR .d3 U
  let Y := (G.lowSide s t)ᶜ
  let u (i : Fin T.n) := K.charge W η C₂ G.q ((T.row i).cut Y) a
  obtain ⟨hc,ha',hf,hd⟩ := G.earning_location ha
  have ht := h.cold_loss hc hd (G.full_close (Finset.mem_filter.mp ha').1 hf) hn
  have hk := G.low_energy h.fits h.measured hc (withinDist_mono (by omega : r-9 ≤ r-8) hd)
    (G.outside_lit hn)
  have he : G.physicalFee R C₂ F β a = β a := by
    rw [physicalFee,max_eq_left (sub_nonpos.mpr hk),add_zero]
  have h₁ : T.ν.mean u ≤ T.ν.mean (cost a)/c₀ :=
    mean_price_le h.cell (fun i hi => (h.cold.paid a hc hd hn i hi).2.2)
  have h₂ : β a ≤ T.ν.mean u + δ₂ :=
    ht.2.trans (add_le_add (T.ν.mean_le fun i _ =>
      le_add_of_nonneg_right (le_max_left _ _)) le_rfl)
  have h₃ : T.ν.mean (fun i => min (u i) (((G.q:ℝ)/R)^3)) ≤ T.ν.mean u :=
    T.ν.mean_le fun i _ => min_le_left _ _
  unfold profile Cells.pairedCharge
  rw [he]
  refine (add_le_add (min_le_left _ _) h₃).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [h₁,h₂]

lemma earns_price (ha : a ∈ G.earns s r) :
    G.profile K W η C₂ F β T (G.lowSide s t)ᶜ a ≤
      2/c₀*T.ν.mean (cost a) + 2*G.allocation s r (polaronR .d3 U) C₂ F a + δ₂ := by
  have hr := polaronR_pos .d3 h.positive
  by_cases hn : a ∈ G.halo s r (polaronR .d3 U) C₂ F
  · have hc := (G.earning_location ha).1
    have hp := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cell.le)
      (T.ν.mean_nonneg (h.cold.nonnegative a hc))
    have he := (G.profile_bounds (D := K) (W := W) (η := η) (C₂ := C₂) (F := F)
      (T := T) (Y := (G.lowSide s t)ᶜ) hr h.beta a).2
    linarith only [he,hp,h.error₂,G.allocation_large hn]
  exact (h.profile_cold ha hn).trans (add_le_add_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (G.allocation_nn _ _ hr _ _ _))) _)

theorem earns_total :
    ∑ a ∈ G.earns s r, G.profile K W η C₂ F β T (G.lowSide s t)ᶜ a ≤
      2/c₀ * (∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) +
      666000 * heatPayment .d3 (M := G.M) (r := r) G.grid (polaronR .d3 U) C₂ (G.phase s .full) F +
      δ₂ * collarFactor .d3 G.M * G.payment U s ψ := by
  have hr := polaronR_pos .d3 h.positive
  have hsub : G.earns s r ⊆ corners .d3 L G.q := fun _ ha => (G.earning_location ha).1
  have hcol : G.earns s r ⊆ G.collar s G.M := fun _ ha => (G.earning_location ha).2.1
  have hh := Finset.sum_le_sum fun _ ha => h.earns_price ha
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) (div_nonneg (by norm_num) h.cell.le)
  · have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.allocation_nn s r hr C₂ F a).trans (G.allocation_sum s r hr h.threshold h.measured)
    linarith only [h₁]
  have h₂ := (Nat.cast_le.mpr (Finset.card_le_card hcol)).trans
    (G.collar_card_price U s (by have := h.fits; omega) h.normalized)
  linarith only [mul_le_mul_of_nonneg_left h₂ h.error₂]

end SurfaceData

end ExactHubbard.Layout
