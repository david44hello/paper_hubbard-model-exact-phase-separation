-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarEdge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}
open FixedU.Marginal
variable {C₀ C₁ Cw a ε η x : ℝ} {Z : Interaction .d2} {H : Contacts Z U b}
    {K : Cells .d2 L (polaronR .d2 U) w}

set_option maxHeartbeats 1900000 in
theorem planar_interface :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ {L r p p₁ l l₁ n : ℕ} [NeZero L] [NeZero p] [NeZero p₁] (G : Layout .d2 L) {s : G.Record}
      {F : Heat.Family (Fin n) .d2 L} {Y : Region .d2 L}
      {R w b μ η τ δ C₁ Cw C₂ : ℝ} {D : Cells .d2 L R w} {W : Window}
      {T : SpinTable .d2 L},
    Sample T p p₁ l l₁ G.q F Y D W μ δ τ η → G.PlanarBoundaryFull s r b R T →
    0 < R → 1 ≤ w → w ≤ 3*((G.q:ℝ)/R) → 0 ≤ b → 0 < η → 2*η ≤ b → 1 ≤ C₁ → 0 ≤ Cw →
    let β := planeBeta T D η G.q
    let e := familyExcess p₁ l₁ G.q W R F
    let z := G.planeProfile D W η C₂ F (β+e) T Y
    PlanarCost.interfaceCost p p₁ l l₁ G.q W D C₁ Cw C₂ b τ η (G.dense s r) F ≤
      collarPayment .d2 ((G.q:ℝ)/R) w b (2*C₁*(1+B)) (2*C₁*H*3^Dim.d2.toNat+2*Cw)
        (G.boundarySet s r) z := by
  obtain ⟨B,H,hB,hH,h⟩ := empty_price_physical .d2
  refine ⟨B+6,H,by positivity,hH,?_⟩
  intro L r p p₁ l l₁ n _ _ _ G s F Y R w b μ η τ δ C₁ Cw C₂ D W T hT hfull hR hw hw3 hb hη he hc hk
    β e z
  let S := surfaceCubes .d2 G.q (G.dense s r)
  let u := (G.q:ℝ)/R
  have hu : 0 < u := div_pos (Nat.cast_pos.mpr G.grid.positive) hR
  have hβ (a) : 0 ≤ (β+e) a := add_nonneg (planeBeta_nonneg ..) (familyExcess_nonneg ..)
  have hz (a) : 0 ≤ z a := (G.planar_profile_bounds hR hβ a).1
  let v := PlanarCost.gamma p p₁ l l₁ G.q W D τ η C₂ F
  let E := labelEmpty p l G.q D τ η F
  let price a := (C₁/w+C₁*(12*b)+1/w)*u + C₁/u * E a + Cw/u * min (v a) (u^2)
  have hprice : PlanarCost.interfaceCost p p₁ l l₁ G.q W D C₁ Cw C₂ b τ η (G.dense s r) F =
      ∑ a ∈ S, price a := by
    simp only [PlanarCost.interfaceCost,price,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum, S,E,v,u]
    ring
  rw [hprice]
  refine sum_surface_price S z hz hu (zero_lt_one.trans_le hw) (by positivity) (by positivity)
    hb (by positivity) hH.le price ?_
  intro a ha
  have hh := h T.ν G.grid D (fun i => (T.row i).raw) (fun i => (T.row i).low)
    b (2*η) C₂ (Heat.fiveEnergy .d2 R G.q F) a
    (fun i _ => by rw [(T.row i).full]; exact Finset.subset_univ _) hR hw hw3 hb (by positivity)
    he (Finset.mem_filter.mp ha).1
    (fun i hi y hy => hfull i hi y (Finset.mem_biUnion.mpr ⟨a,ha,hy⟩))
  have hv (y) : min (G.planePhysicalFee R C₂ F β y) (u^2) ≤ z y := by
    refine le_trans ?_ (G.planar_profile_cap hR y)
    exact min_le_min (add_le_add (le_add_of_nonneg_right (familyExcess_nonneg ..)) le_rfl) le_rfl
  have hem : E a ≤ 2*(B*b*u^2 + H * ∑ y ∈ neighborhood .d2 G.q 1 a, z y) :=
    (hT.empty a).trans (mul_le_mul_of_nonneg_left (hh.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hv y) hH.le)))
      (by norm_num))
  simp only [Dim.toNat,Nat.reduceSub,pow_one]
  exact planar_price_point hu (zero_lt_one.trans_le hw) hc hk hem (G.planar_fee_cap hR hT C₂)

end ExactHubbard.Layout
