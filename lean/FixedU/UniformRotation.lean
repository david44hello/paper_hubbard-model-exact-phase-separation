-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.AdmissibleCut
public import FixedU.LocalCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace BeforeCut
variable {d : Dim} {U c C C₀ κ : ℝ}

/-- The untruncated construction needed on every torus larger than twice
the cutoff. This supplies a common admissible finite-range recipe even at
the smaller volumes in the definition of Admissible. -/
def Uniform (d : Dim) : Prop :=
  ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧ ∀ᶠ U : ℝ in atTop,
    let n := ADHH.steps U (54 * Real.pi * M₀)
    let κ := 1 / (1 + Real.log (n+1))
    1 ≤ n ∧ c * U / (Real.log U)^3 ≤ n ∧ c / Real.log U ≤ κ ∧
    ∃ P Q : Series d, Shapes P ∧ Shapes Q ∧
    ∃ correction : Probe d → Series d, (∀ T, Shapes (correction T)) ∧
    ∀ L : ℕ, ∀ [NeZero L], 2 * radius d U < L → IsEvenTorusSize L →
      ∃ (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A B : Family d L),
        Agrees P A ∧ Agrees Q B ∧ Dressed Y A B U c C κ n ∧ Transforms Y U C κ correction

theorem Uniform.law (h : Uniform d) : Law d := by
  obtain ⟨c,C,M,hc,hC,hM,h⟩ := h
  refine ⟨c,C,M,hc,hC,hM,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨h1,h2,h3,P,Q,hp,hq,F,hf,hbig⟩ := hu
  refine ⟨h1,h2,h3,P,Q,hp,hq,F,hf,?_⟩
  filter_upwards [eventually_gt_atTop (2*radius d U)] with L hL
  intro inst ht
  exact hbig L hL ht

/-- This finite-order input involves just the hopping terms, with no
dressed Hamiltonian. -/
def Bonds (d : Dim) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ U : ℝ in atTop, ∃ Q : Series d, Shapes Q ∧
    ∀ L : ℕ, ∀ [NeZero L], 2 * radius d U < L → IsEvenTorusSize L → BondData Q U C₀ L

lemma enlarge (d : Dim) {L : ℕ} [NeZero L] {A : Op d L} {F : Family d L}
    {t v : ℝ} (hv : t ≤ v) (h : LocalDecomposition A F t) : LocalDecomposition A F v :=
  {h with moment := fun x => (h.moment x).trans (by linarith)}

def MotionEstimate (d : Dim) : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), 0 < U → ∀ (n : ℕ) (X : Rotation d L),
      Generators X.Y U c C n → SiteMotion X U B

/-- A common expansion gives all strengths and ranges in (Z1)–(Z3)
before the thermodynamic limit, with no assumption on a sector minimum. -/
theorem rotation_of_uniform (h : Uniform d) (hb : Bonds d) (hm : MotionEstimate d) :
    RotationLaw d := by
  obtain ⟨c,C,M,hc,hC,_,h⟩ := h
  obtain ⟨C₀,h0,hb⟩ := hb
  obtain ⟨v,hv,hm⟩ := hm c C hc hC
  let K := max (accuracy c C) (max v (8*C))
  have h1 : accuracy c C ≤ K := le_max_left _ _
  have h2 : v ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 8*C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀,K,h0,hv.trans_le h2,?_⟩
  filter_upwards [h,hb,remainder_at_top d hc hC,eventually_gt_atTop (1:ℝ)] with U hu hQ hk hU
  obtain ⟨Q,hq,hbond⟩ := hQ
  obtain ⟨_,hn,hκ,P,_,hp,_,_,_,hdata⟩ := hu
  have hu' := zero_lt_one.trans hU
  obtain ⟨hpos,htall,hr,hsmall⟩ := hk _ _ hκ hn
  have hZ := admissible hp hq hr (Nat.floor_le (Real.sqrt_nonneg _))
    h0 hU hc hC hκ (n := ADHH.steps U (54 * Real.pi * M)) (by
      intro L inst hL ht
      obtain ⟨Y,A,B,ha,_,hd,_⟩ := hdata L hL ht
      exact ⟨hbond L hL ht,Y,A,B,ha,hd⟩)
  refine ⟨model (radius d U) P Q,Perturbation.increase (div_pos (by norm_num) hu') hZ
    (mul_le_mul_of_nonneg_right h1 (by positivity)),?_⟩
  filter_upwards [eventually_gt_atTop (2*radius d U)] with L hL
  intro inst ht
  obtain ⟨Y,A,B,ha,_,hd,_⟩ := hdata L hL ht
  have hq' := hbond L hL ht
  let X := cutRotation Y A (radius d U)
  refine ⟨X,⟨hd.preserves _,hd.residual hpos.le hsmall,
    hd.projected hp hq ha hq'.recipe hr (by omega) hq'.diagonal,
    ⟨_,enlarge d h3 (hd.local_cut hpos htall hC.le _)⟩⟩,?_⟩
  intro x y
  exact (hm L U hu' _ X hd.generators x y).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hu'.le) (norm_nonneg _))

end BeforeCut

end FixedU
