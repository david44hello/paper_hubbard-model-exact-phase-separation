-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarHot
public import ExactHubbard.ColdPrices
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
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}

def planeUnitPrice (R b cp : ℝ) :=
  cp * b ^ ((Dim.d2.toReal-1)/Dim.d2.toReal) * ((G.q:ℝ)/R)^1

lemma planar_unit_price_pos (hr : 0 < R) (hb : 0 < b) (hc : 0 < cp) : 0 < G.planeUnitPrice R b cp := by
  have hq := G.grid.positive
  unfold planeUnitPrice
  positivity

lemma planar_unit_le (hr : 0 < R) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : 0 < cp) :
    G.planeUnitPrice R b cp ≤ cp * ((G.q:ℝ)/R)^1 := by
  have hh : b ^ ((Dim.d2.toReal-1)/Dim.d2.toReal) ≤ 1 :=
    Real.rpow_le_one hb.1.le (by linarith only [hb.2]) (by norm_num [Dim.toReal,Dim.toNat])
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hh) (by positivity)

structure PlanarColdPrices (G : Layout .d2 L) (F : Heat.Family ι .d2 L) (s : G.Record) (r : ℕ)
    {R w : ℝ} (D : Cells .d2 L R w) (W : Window) (η C₂ b cp c₀ : ℝ)
    (T : SpinTable .d2 L) (Z : Region .d2 L) (cost : Sites .d2 L → Fin T.n → ℝ) : Prop where
  nonnegative : ∀ a ∈ corners .d2 L G.q, ∀ i, 0 ≤ cost a i
  paid : ∀ a ∈ corners .d2 L G.q, G.closeToEdge s .full (r-9) a →
    a ∉ G.planeHalo s r R C₂ F → ∀ i, 0 < T.ν.weight i →
    let p := (T.row i).cut Z
    let y := cubeOcc p G.grid R a
    (((b/9 ≤ y ∧ y ≤ 1-b/2) ∨ 2 ≤ y) → G.planeUnitPrice R b cp * (1+y) ≤ cost a i) ∧
    (∀ z ∈ corners .d2 L G.q, torusMaxDist a z ≤ G.q →
      1-2*b ≤ y → cubeOcc p G.grid R z ≤ b/3 → G.planeUnitPrice R b cp ≤ cost a i + cost z i) ∧
    c₀ * D.charge W η C₂ G.q p a ≤ cost a i

set_option maxHeartbeats 950000 in
theorem planar_cold_prices (hr : 10 ≤ r) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : 0 < cp)
    (hR : 0 < R) (hq : 4*R ≤ (G.q:ℝ)) (hw : 0 < w*R) (h21 : 21*w*R ≤ (G.q:ℝ))
    (hπ : ∀ I, 0 < π.weight I → G.NearDense s r I)
    (hA : CubeBudget G.grid W (fun _ : Unit => D) μ η C₂ b cT cp c₀ ξ₀ A)
    (hj : ∀ i, 0 < T.ν.weight i → ∀ I, 0 < π.weight I →
      WeakExchange.Pair.preserves R (G.planeKeptPair s r R C₂ F T Z i) (J i I) Iᶜ) :
    G.PlanarColdPrices F s r D W η C₂ b cp c₀ T Z (planeLocalShare T π A J) := by
  refine ⟨fun a ha i => π.mean_nonneg (fun I => hA.nonneg _ a ha),?_⟩
  intro a ha hwd hn i hi p y
  have h (I) (hI : 0 < π.weight I) := Heat.replacement_fiveCube_invariance
    G.grid hr hq hw h21 ha hwd hn (hπ I hI).1 (p := p) (hj i hi I hI)
  have hy (I) (hI : 0 < π.weight I) : cubeOcc (J i I) G.grid R a = y :=
    ((h I hI).1 a (Absorb.mem_neighborhood_self _ _ _)).2
  refine ⟨?_,?_,?_⟩
  · intro htest
    apply constant_mean_le
    intro I hI
    rw [← hy I hI] at htest ⊢
    refine le_trans (le_of_eq ?_) (hA.pay_mixed_high (J i I) a ha htest)
    unfold planeUnitPrice
    rw [mul_right_comm]
    rfl
  · intro z hz hd h₁ h₂
    unfold planeLocalShare
    rw [← Law.mean_add]
    apply constant_mean_le
    intro I hI
    have hnz : z ∈ neighborhood .d2 G.q 1 a :=
      (mem_neighborhood_iff G.grid.positive G.grid.divides ha hz).mpr
        (by rw [one_mul,torusMaxDist_comm]; exact hd)
    have hz' := ((h I hI).1 z hnz).2
    rw [← hy I hI] at h₁
    rw [← hz'] at h₂
    exact (G.planar_unit_le hR hb hc).trans (hA.pay_neighbor _ a ha z hz hd h₁ h₂)
  apply constant_mean_le
  intro I hI
  rw [← (h I hI).2 D W η]
  exact hA.charge_le () _ a ha

end ExactHubbard.Layout
