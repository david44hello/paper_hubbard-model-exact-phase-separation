-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideBonds
public import ExactHubbard.WideAverage
public import ExactHubbard.SurfaceRegister
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideStrip2D SquareTJ.WideStripZ SquareTJ.Wide.Near SquareTJ.Wide.SingleNear
open HubbardDoping.Spin (Label)
open scoped ComplexOrder

variable {L p l q kc : ℕ} [NeZero L] [NeZero p] {R w ς ζ : ℝ} {O I : Region .d2 L}
  (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  (hi : I.Nonempty) (hpart : ∀ D : CellIndex .d2 p, partCell P D ⊆ I ∨ partCell P D ⊆ Iᶜ)
  {κ : Type} [Fintype κ] {f : Family κ L} (hf : nsq f = 1)


theorem local_prices : LocalPrices := by
  intro L p l _ _ I hp h2l P hi hpart κ _ f hf ς hς hς1 ζ R kc Y E s
  obtain ⟨hint,hle⟩ := vector_bonds hp h2l P hi hpart hf hς hς1 ζ R kc Y
  have hd : ∀ x ∈ crudeLayer .d2 I Y (5 * ζ * R),
      Integrable (fun ω => JointHotCut.density s ω x)
        (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) ∧
      (∫ ω, JointHotCut.density s ω x
        ∂readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) =
        Exclusion.siteWt s.wave x := fun x hx =>
    JointHotCut.integral_density s zero_lt_one (crudeLayer_subset_compl I Y (5 * ζ * R) hx)
  have hc : Integrable (fun ω => (∑ x ∈ crudeLayer .d2 I Y (5 * ζ * R),
      JointHotCut.density s ω x) / R ^ 2)
      (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) :=
    (integrable_finsetSum _ fun x hx => (hd x hx).1).div_const _

  refine ⟨hint.add hc,?_⟩
  refine (integral_add hint hc).le.trans ?_
  rw [integral_div,
    integral_finsetSum _ fun x hx => (hd x hx).1,Finset.sum_congr rfl fun x hx => (hd x hx).2]
  unfold stripSum crudeQ2DC
  rw [Finset.sum_add_distrib]
  refine add_le_add hle (le_of_eq ?_)
  rw [← WeakExchange.occupation_eq_sum_siteWt]
  change occupation .d2 _ f / _ = _
  unfold crudeQ2D_iiiC
  rw [← Finset.sum_div,Coherent.occupation_register]

open SquareTJ.Wide.SingleLocal
lemma strip_subset {J : Region .d2 L} (hq : 0 < q) (hd : q ∣ L) (hR : 0 < R)
    (hwR : 1 ≤ 10*w*R) (hz : 4*ζ ≤ 10*w) (hloc : ExceptionMap.Localized R w q O J)
    (hJ_ne : J.Nonempty) (f : CWave .d2 L) :
    crudeQ2D_iC ς ζ R kc P J Finset.univ f + crudeQ2D_iiC ς ζ R kc P J Finset.univ f ≤
      ∑ z ∈ surfaceCubes .d2 q O, crudeQ2DC ς ζ R kc P J (cube q z) f := by
  rw [SquareTJ.WideStripZ.crudeQ2D_iC_univ_eq_sum_corners hq hd, SquareTJ.WideStripZ.crudeQ2D_iiC_univ_eq_sum_corners hq hd,
    ← Finset.sum_add_distrib]
  have hsub : surfaceCubes .d2 q O ⊆ corners .d2 L q := Finset.filter_subset _ _
  have hz0 : ∑ Q ∈ corners .d2 L q, (crudeQ2D_iC ς ζ R kc P J (cube q Q) f +
        crudeQ2D_iiC ς ζ R kc P J (cube q Q) f) =
      ∑ Q ∈ surfaceCubes .d2 q O, (crudeQ2D_iC ς ζ R kc P J (cube q Q) f +
        crudeQ2D_iiC ς ζ R kc P J (cube q Q) f) := by
    refine (Finset.sum_subset hsub fun Q hQ hn => ?_).symm
    obtain ⟨h1, h2⟩ := strip_bonds_empty hq hd hR hwR hz hloc hJ_ne hQ hn
    simp [crudeQ2D_iC, crudeQ2D_iiC, h1, h2]
  rw [hz0]
  refine Finset.sum_le_sum fun z _ => le_add_of_nonneg_right ?_
  exact div_nonneg (Crude.occupation_nonneg .d2 _ _) (sq_nonneg _)

theorem strip_prices : StripPrices := by
  intro L p l q kc _ _ R w ς ζ O I hp h2l P hi hpart κ _ f hf hς hς1 hq hd hr hw hz hl E
  have he : sideWideStrip (E.noRead 1 hf) R ζ ς kc =
      sideBonds hp h2l P hi hpart hf ς ζ R kc Finset.univ := by
    funext ω
    have hbd : boundaryBondsIn .d2 L I Finset.univ = boundary .d2 L I := by
      ext e; simp [boundaryBondsIn]
    unfold sideBonds
    rw [hbd]
    rfl
  rw [he,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  refine (vector_bonds hp h2l P hi hpart hf hς hς1 ζ R kc Finset.univ).2.trans ?_
  unfold stripSum
  rw [Finset.sum_comm (s := surfaceCubes .d2 q O)]
  exact Finset.sum_le_sum fun i _ => strip_subset P hq hd hr hw hz hl hi _

theorem physical_average {C₀ c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100) : Averaged C₀ c₀ :=
  averaged (local_comparison local_prices strip_prices h0 h1)

end PlanarCost

end ExactHubbard.Coherent
