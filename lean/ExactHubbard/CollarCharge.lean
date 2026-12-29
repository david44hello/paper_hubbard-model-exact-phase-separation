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
open GlueAverage
variable {a c k A B C : ℝ} {O : Region .d3 L} {q : ℕ}

lemma charge_sum (S : Finset (Sites .d3 L)) (s : ℝ)
    (hs : 0 < s) (hw : 0 < w) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : a ≤ A) (hc : c ≤ A) (hc' : 0 ≤ c) (hk : k ≤ Cw) (hk' : 0 ≤ Cw)
    (E v g : Sites .d3 L → ℝ) (hg : ∀ z, 0 ≤ g z) (hv : ∀ z, 0 ≤ v z)
    (hcap : ∀ z, min (v z) (s^3) ≤ g z)
    (he : ∀ z ∈ S, E z ≤ B*b*s^3 + C * ∑ y ∈ neighborhood .d3 q 1 z, min (v y) (s^3)) :
    (∑ z ∈ S, (a/w * s^2 + c/s * E z + k/s * min (v z) (s^3))) ≤
      collarPayment .d3 s w b (A*(1+B)) (A*C*3^Dim.d3.toNat+Cw)
        (neighborCover .d3 q S) g := by
  refine sum_surface_price S g hg hs hw hA hk' hb hB hC _ ?_
  intro z hz
  have hn := Finset.sum_le_sum (s := neighborhood .d3 q 1 z) fun y _ => hcap y
  have he' := (he z hz).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hC))
  have he₀ : 0 ≤ B*b*s^3 + C * ∑ y ∈ neighborhood .d3 q 1 z, g y :=
    add_nonneg (by positivity) (mul_nonneg hC (Finset.sum_nonneg fun y _ => hg y))
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hw.le) (by positivity)) ?_) ?_
  · exact (mul_le_mul_of_nonneg_left he' (div_nonneg hc' hs.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hs.le) he₀)
  exact mul_le_mul (div_le_div_of_nonneg_right hk hs.le) (hcap z)
    (le_min (hv z) (by positivity)) (div_nonneg hk' hs.le)

theorem first_collar :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {L r p l : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
      {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {Y : Region .d3 L}
      {R w b μ η τ δ a c k A C₂ Cw : ℝ} {D : Cells .d3 L R w} {W : Window}
      {T : SpinTable .d3 L} (hp : CellParams L p l) (hτ : 0 < τ),
    T.Realizes G hp hτ Y F D W μ δ η → G.BoundaryFull s r b R T →
    0 < R → 1 ≤ w → w ≤ 3*((G.q:ℝ)/R) → 0 ≤ b → 0 < η → 2*η ≤ b →
    0 ≤ A → a ≤ A → c ≤ A → 0 ≤ c → k ≤ Cw → 0 ≤ Cw →
    let hv := validCellParams_iff_cellParams.mpr hp
    let β := recordBeta hv hτ G.q D η F
    let z := G.profile D W η C₂ F β T Y
    firstPrice G.q R w a c k (G.dense s r) (recordEmpty hv hτ G.q D η F)
      (fun a => β a + Cube.surplus R C₂ G.q F a) ≤
    collarPayment .d3 ((G.q:ℝ)/R) w b (A*(1+B)) (A*C*3^Dim.d3.toNat+Cw)
      (G.boundarySet s r) z := by
  obtain ⟨B,C,hB,hC,h⟩ := empty_price_physical .d3
  refine ⟨B,C,hB,hC,?_⟩
  intro L r p l _ G s ι _ F Y R w b μ η τ δ a c k A C₂ Cw D W T hp hτ
    hT hfull hR hw hw3 hb hη he hA ha hc hc' hk hk' hv β z
  have hβ := recordBeta_nonneg hv hτ G.q D η F
  let γ := G.physicalFee R C₂ F β
  have hv₀ (a) : 0 ≤ β a + Cube.surplus R C₂ G.q F a :=
    add_nonneg (hβ a) (le_max_right _ _)
  have hle (a) (hac : a ∈ corners .d3 L G.q) : β a + Cube.surplus R C₂ G.q F a ≤ γ a := by
    refine add_le_add le_rfl ?_
    rw [Cube.surplus,max_comm]
    exact max_le_max le_rfl (sub_le_sub (by
      exact mul_le_mul_of_nonneg_left (Crude.kinetic_mono
        (enlarged_subset_fiveCube G.grid.positive G.grid.divides
          hac) F) (sq_nonneg R)) le_rfl)
  have hs := div_pos (Nat.cast_pos.mpr G.grid.positive) hR
  have hz (a) : 0 ≤ z a := (G.profile_bounds hR hβ a).1
  have hbase : firstPrice G.q R w a c k (G.dense s r) (recordEmpty hv hτ G.q D η F)
      (fun a => β a + Cube.surplus R C₂ G.q F a) ≤
      firstPrice G.q R w a c Cw (G.dense s r) (recordEmpty hv hτ G.q D η F) γ := by
    refine Finset.sum_le_sum fun y hy => add_le_add le_rfl ?_
    exact mul_le_mul (div_le_div_of_nonneg_right hk hs.le)
      (min_le_min (hle y (Finset.mem_filter.mp hy).1) le_rfl)
      (le_min (hv₀ y) (by positivity)) (div_nonneg hk' hs.le)
  refine hbase.trans ?_
  refine charge_sum (surfaceCubes .d3 G.q (G.dense s r)) _ hs (zero_lt_one.trans_le hw)
    hb hA hB.le hC.le ha hc hc' le_rfl hk' (recordEmpty hv hτ G.q D η F) γ z hz (G.fee_nonneg hβ _ _ _)
    (fun a => G.profile_cap hR a) ?_
  intro a ha'
  have hh := h T.ν G.grid D (fun i => (T.row i).raw) (fun i => (T.row i).low)
    b (2*η) C₂ (Heat.fiveEnergy .d3 R G.q F) a
    (fun i _ => by rw [(T.row i).full]; exact Finset.subset_univ _) hR hw hw3 hb (by positivity)
    he (Finset.mem_filter.mp ha').1
    (fun i hi y hy => hfull i hi y (Finset.mem_biUnion.mpr ⟨a,ha',hy⟩))
  dsimp only at hh
  rw [G.fee_exact hT] at hh
  exact (hT.empty a).symm.trans_le hh

end ExactHubbard.Layout
