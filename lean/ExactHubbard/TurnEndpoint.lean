-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnResidual
public import ExactHubbard.SharpGradient
import all FixedU.GainEndpoints
import all FixedU.GainLast
import all FixedU.GainFromPoint
import all ExactHubbard.PlanarGain
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

open Filter Topology

/-- Estimates for the endpoints of regular lines. The two leading energies
have their physical coefficient. The other terms can use any error that is
small compared with the indicated powers of the mesh and window sizes. -/
def EndpointBoundAt : Prop :=
  ∃ A : ℝ, 0 < A ∧
    let c₁ : ℝ := 1/10
    ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → δ ≤ reserve →
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
    ∀ᶠ R : ℝ in atTop, ∀ (s l q : ℕ),
      R^((1:ℝ)/3+c₁) ≤ l → (l:ℝ) ≤ R^(1-c₁) →
      R^(1-c₁/2) ≤ s → (s:ℝ) ≤ R → R ≤ q →
      ∀ [Mesh] (L : ℕ) [NeZero L], 4000*l ≤ L → s ≤ L →
        ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
        (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
        ∀ φ : ComplexWave .d2 L, ∃ K : ℕ, ∃ θ : ℝ,
        let F := cutSector χ φ
        ResidualAt (bothAt b l K θ (wallK l) F) A (δ/4) l s (totalCost R q χ φ)
          (volumeMean (fun v => internalAt l v F b δ))

theorem internal_of_endpointsAt (h : EndpointBoundAt) : InternalBoundAt := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨C,hc,hprice⟩ := residual_meshAt
  obtain ⟨N,hN,hn⟩ := noise_cover
  refine ⟨priceConstant A C,price_pos ha.le (by linarith),fun B hB δ hd hd1 => ?_⟩
  let c : ℝ := 1/10
  have hc0 : 0 < c := by unfold c; norm_num
  let d := δ/4
  have hd0 : 0 < d := by unfold d; positivity
  have hmin := lt_min hd reserve_pos
  obtain ⟨b₀,hb₀,hb⟩ := h B hB (min δ reserve) hmin ((min_le_left _ _).trans hd1) (min_le_right _ _)
  refine ⟨b₀,hb₀,fun b hbb => ?_⟩
  filter_upwards [hb b hbb, large_sizes hc0 4000 (by norm_num) 5,
    large_sizes hc0 (1/d^4) (by positivity) 5, noise_scales hc0 hd0 N,
    k_small hc0 hd0, eventually_ge_atTop (1:ℝ),
    wall_small hc0 (show 0 < 24*d by positivity) 1 B zero_le_one hB.le (8*b+4)]
    with R he hsz hsz' hratio hκ hR hw
  intro n s l q hdn hl hq hlo hhi hrq W hWn hWs _ hWd L _ _ hs M _ hbl χ hχ hLip φ
  have hsL : s ≤ L :=
    (Nat.le_mul_of_pos_left s (show 0 < 2^(n+3) by positivity)).trans hs.torus_size
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hsr : (0:ℝ) < s := by exact_mod_cast hs.s₀_pos
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  obtain ⟨hl5,_,hk,hk1,h4000,_,_⟩ := hsz l s hlo hhi hs.lower
  have hl5' : 5 ≤ l := by exact_mod_cast hl5
  have hL : 4000*l ≤ L := by exact_mod_cast h4000.trans hsl
  have hls : (l:ℝ)/d^4 ≤ s := by
    rw [show (l:ℝ)/d^4 = 1/d^4 * l by ring]
    exact (hsz' l s hlo hhi hs.lower).2.2.2.2.1
  let F := cutSector χ φ
  let T := totalCost R q χ φ
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  obtain ⟨K,θ,hres⟩ := @he s l q hlo hhi hs.lower hs.upper hrq M L _ hL hsL χ hχ hLip φ
  have hN' : Covers (amount (bothAt b l K θ (wallK l) F) Bill.noise) (d^3*s*l*T) :=
    (hn L b l K θ (wallK l) F hl5' (by omega) hk.le hk1 hf).weaken
      (fun _ _ _ => le_rfl)
      (noise_small (by linarith) hlr hd0 hsr.le (hratio l s hlo hs.lower) χ φ)
  have hW := wall_small_unscaled hsr hlr
    (@hw M l L _ s q hlo hhi hs.lower hs.upper hsl hrq χ hχ hLip φ)
  refine @hprice M L _ b l K θ δ A T F W ha.le (totalCost_nn ..) (kinetic_le_cost ..)
    (by omega) hbl hf hd hd1 ?_ ?_ ?_ hWd hl5' hk (hκ l hlo) ?_ ?_ (by omega) ?_ ?_ ?_
  · rwa [hWn]
  · rw [hWn]; exact hs.n₀_pos
  · rw [hWs]; exact hs.s₀_pos
  · rw [hWs]; exact hls
  · rw [hWn,hWs]; exact hs.torus_size
  · rw [hWs]; exact hN'
  · rw [hWs]; exact hW
  · rw [hWs]
    have hlt : min δ reserve / 4 ≤ δ/4 := by gcongr; exact min_le_left _ _
    have ht : 0 ≤ T := totalCost_nn ..
    have hh : 0 ≤ min δ reserve / 4 := by positivity
    refine ⟨?_,hres.weak.weaken (fun _ _ _ => le_rfl) ?_,hres.error.weaken (fun _ _ _ => le_rfl) ?_⟩
    · obtain ⟨e,j,he,hj,hF,hJ,hc⟩ := hres.energy
      refine ⟨e,j,he,hj,hF,hJ,hc.trans ?_⟩
      gcongr
    · gcongr
    · gcongr

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

open Filter Topology

/-- Once the jump estimate is known, the other three terms satisfy their
bounds simultaneously with the same line cutoff and the same mesh. -/
theorem endpoints_of_jumpAt (h : JumpEstimate (1/10)) : EndpointBoundAt := by
  refine ⟨64,by norm_num,fun B hB δ hd hd1 hδg => ?_⟩
  let c : ℝ := 1/10
  have hc : 0 < c := by unfold c; norm_num
  obtain ⟨b₀,hb₀,hgrad⟩ := end_grad_boundSharp δ hd hd1
  obtain ⟨b₁,hj⟩ := h δ hd hd1
  refine ⟨max b₀ b₁,by omega,fun b hb => ?_⟩
  obtain ⟨P,hp,hp'⟩ := hgrad b (by omega)
  obtain ⟨Q,hq,hq'⟩ := end_weak_bound b (by omega)
  have hd' : 0 < δ/4 := by positivity
  filter_upwards [hj b (by omega),approximation_small hc hd' hB b,
    large_sizes hc (P+Q) (by positivity) (8*b+4:ℕ), uniform_rates hc hd b P Q,
    hole_scales hc (show 0 < (δ/4)^3 by positivity) Q,
    eventually_ge_atTop (1:ℝ)] with R hj' ha hs hu hn hR
  intro s l q hlo hhi hstep hsr hrq M L _ hL hsL χ hχ hLip φ
  let F := cutSector χ φ
  let T := totalCost R q χ φ
  have hf : ∀ Y, IsHoleFamily Y (F Y) := CrudeGrad.cutSector_valid χ φ
  obtain ⟨hP,hQ,hgeom⟩ := hu l hlo
  obtain ⟨hm,hθ,hhalf,hmass⟩ := hgeom L (by omega)
  obtain ⟨hlb,hl,_,_,hls,_,_⟩ := hs l s hlo hhi hstep
  have hbl : 8*b+4 ≤ l := by exact_mod_cast hlb
  have hsl : (s:ℝ) ≤ L := by exact_mod_cast hsL
  have hPL : P*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hQL : Q*l ≤ L := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le)
    (Nat.cast_nonneg _)).trans (hls.trans hsl)
  have hkt : kinG F + holeG F/R^2 ≤ T :=
    le_add_of_nonneg_right (div_nonneg (Crude.occupation_nonneg ..) (sq_nonneg _))
  have he := hp' L l (levels l) (wallK l) (lineTol l) F hm.big hPL (by omega)
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hmass hm.fraction hf
  have hw := hq' L l (levels l) (wallK l) (lineTol l) F hm.big hQL
    hm.dyadic hm.top hm.pos hm.small hm.good hhalf hm.fraction hf
  have j := @hj' l hlo hhi M L _ (hstep.trans hsl) F hf
  refine ⟨levels l,lineTol l,residual_introAt hd hd1
    (hδg.trans (by unfold HubbardPlane.reserve; linarith only [turn_hi])) (by omega) (by omega) (by omega)
    (kinetic_le_cost R q χ φ) hf ?_ ?_ ?_ ?_⟩
  · exact free_capSharp hd hf (kinetic_le_cost R q χ φ) hP he
  · exact j.weaken (fun _ _ _ => le_rfl) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt hd.le))
  · exact weak_cap (by linarith) (by linarith) hd hf hkt hQ (hn l hlo) hw
  · exact @ha s l q hlo hhi hstep hsr hrq M L _ hsL (levels l) (lineTol l) (wallK l)
      hm (by linarith) rfl χ hχ hLip φ

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

open Filter Topology
open FluxConstants (fraction loss)

theorem endpoints_of_directionalAt (hp : DirectionalFlux) : EndpointBoundAt :=
  endpoints_of_jumpAt (jump_of_directional (by norm_num) hp)

end SquareTJ.Large31

namespace ExactHubbard.Coherent

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.Large31

/-- The planar gain at any fixed coefficient in the rational interval. -/
theorem square_gainAt : PositiveGain turn :=
  gain_of_internalAt (internal_of_endpointsAt
    (endpoints_of_directionalAt (directional_of_two row_zero_verified row_rem_verified)))

end PlanarCost
end ExactHubbard.Coherent
