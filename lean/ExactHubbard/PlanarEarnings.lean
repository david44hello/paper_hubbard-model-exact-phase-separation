-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarData
public import ExactHubbard.Earnings
public import ExactHubbard.PlanarZone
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {n : ℕ} {F : Heat.Family (Fin n) .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}

lemma planar_earning_location (ha : a ∈ G.earns s r) :
    a ∈ corners .d2 L G.q ∧ a ∈ G.collar s G.M ∧ G.kind s a = .full ∧
    G.closeToEdge s .full (r-9) a := by
  obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc,hk,he⟩ := mem_collar_iff.mp ha
  have hf := (G.rich_phase _ _ _).mp hk
  exact ⟨hc,(Finset.mem_filter.mp (G.in_band (by rwa [G.centers_zero]) hf he)).1,hf,hd⟩

namespace PlanarSurfaceData
variable {G}
    (h : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h
variable (e : Sites .d2 L → ℝ)

lemma profile_cold (ha : a ∈ G.earns s r) (hn : a ∉ G.planeHalo s r (polaronR .d2 U) C₂ F) :
    G.planeProfile K W η C₂ F (β+e) T (G.lowSide s t)ᶜ a ≤
      2/c₀*T.ν.mean (cost a) + δ₂ + e a := by
  let R := polaronR .d2 U
  let Y := (G.lowSide s t)ᶜ
  let u (i : Fin T.n) := K.charge W η C₂ G.q ((T.row i).cut Y) a
  obtain ⟨hc,ha',hf,hd⟩ := G.planar_earning_location ha
  have ht := h.cold_loss hc hd (G.full_close (Finset.mem_filter.mp ha').1 hf) hn
  have hk := G.planar_low_energy h.fits h.measured hc (withinDist_mono (by omega : r-9 ≤ r-8) hd)
    (G.planar_outside_lit hn)
  have he : G.planePhysicalFee R C₂ F (β+e) a = β a + e a := by
    rw [planePhysicalFee,max_eq_left (sub_nonpos.mpr hk),add_zero,Pi.add_apply]
  have h₁ : T.ν.mean u ≤ T.ν.mean (cost a)/c₀ :=
    mean_price_le h.cell (fun i hi => (h.cold.paid a hc hd hn i hi).2.2)
  have h₂ : β a ≤ T.ν.mean u + δ₂ :=
    ht.2.trans (add_le_add (T.ν.mean_le fun i _ =>
      le_add_of_nonneg_right (le_max_left _ _)) le_rfl)
  have h₃ : T.ν.mean (fun i => min (u i) (((G.q:ℝ)/R)^2)) ≤ T.ν.mean u :=
    T.ν.mean_le fun i _ => min_le_left _ _
  unfold planeProfile Cells.pairedCharge
  rw [he]
  refine (add_le_add (min_le_left _ _) h₃).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [h₁,h₂]

variable (he : ∀ a, 0 ≤ e a)
include he

lemma earns_price (ha : a ∈ G.earns s r) :
    G.planeProfile K W η C₂ F (β+e) T (G.lowSide s t)ᶜ a ≤
      2/c₀*T.ν.mean (cost a) + 2*G.planeAllocation s r (polaronR .d2 U) C₂ F a + δ₂ +
      (if a ∈ G.earning s r (polaronR .d2 U) C₂ F then e a else 0) := by
  have hr := polaronR_pos .d2 h.positive
  by_cases hn : a ∈ G.planeHalo s r (polaronR .d2 U) C₂ F
  · have hc := (G.planar_earning_location ha).1
    rw [ite_eq_right (show a ∉ G.earning s r (polaronR .d2 U) C₂ F from fun h => (Finset.mem_filter.mp h).2.2.2 hn),add_zero]
    have hp := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cell.le)
      (T.ν.mean_nonneg (h.cold.nonnegative a hc))
    have he := (G.planar_profile_bounds (D := K) (W := W) (η := η) (C₂ := C₂) (F := F)
      (T := T) (Y := (G.lowSide s t)ᶜ) hr (β := β+e) (fun z => add_nonneg (h.beta z) (he z)) a).2
    linarith only [he,hp,h.error₂,G.planar_allocation_large hn]
  obtain ⟨hc,_,hk,hd⟩ := G.planar_earning_location ha
  rw [ite_eq_left (show a ∈ G.earning s r (polaronR .d2 U) C₂ F from Finset.mem_filter.mpr ⟨hc,hk,hd,hn⟩)]
  linarith only [h.profile_cold e ha hn,G.planar_allocation_nn s r hr C₂ F a]

theorem earns_total :
    ∑ a ∈ G.earns s r, G.planeProfile K W η C₂ F (β+e) T (G.lowSide s t)ᶜ a ≤
      2/c₀ * (∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) +
      666000 * heatPayment .d2 (M := G.M) (r := r) G.grid (polaronR .d2 U) C₂ (G.phase s .full) F +
      δ₂ * collarFactor .d2 G.M * G.payment U s ψ +
      ∑ a ∈ G.earning s r (polaronR .d2 U) C₂ F, e a := by
  have hr := polaronR_pos .d2 h.positive
  have hsub : G.earns s r ⊆ corners .d2 L G.q := fun _ ha => (G.planar_earning_location ha).1
  have hcol : G.earns s r ⊆ G.collar s G.M := fun _ ha => (G.planar_earning_location ha).2.1
  have hh := Finset.sum_le_sum fun _ ha => h.earns_price e he ha
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun a _ _ => he a)))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) (div_nonneg (by norm_num) h.cell.le)
  · have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.planar_allocation_nn s r hr C₂ F a).trans (G.planar_allocation_sum s r hr h.threshold h.measured)
    linarith only [h₁]
  have h₂ := (Nat.cast_le.mpr (Finset.card_le_card hcol)).trans
    (G.collar_card_price U s (by have := h.fits; omega) h.normalized)
  linarith only [mul_le_mul_of_nonneg_left h₂ h.error₂]

end PlanarSurfaceData

end ExactHubbard.Layout
