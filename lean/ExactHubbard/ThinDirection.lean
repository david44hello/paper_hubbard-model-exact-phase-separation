-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinSpin
public import ExactHubbard.ThinPlacement
public import ExactHubbard.DrawPrices
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.Thin

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry Join Restore
variable {d : Dim} {L l : ℕ} [NeZero L] {U C₀ ε p a₀ D : ℝ}
  {Z : Interaction d} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open FullCharge GlueAverage CellSurface
variable {q b : ℕ} {μ : ℝ} {O : Region d L}


open ReadingMatch.Restricted
open FixedU.Selected

def OnSurface (T : Choice d L b l) (q : ℕ) (O : Region d L) :=
  ∀ P i, ∀ z ∈ surfaceCubes d q O, (Geometry.cell L b l P i ∩ cube q z).Nonempty →
    Geometry.cell L b l P i ∈ T P

theorem select_direction (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q l : ℕ} [NeZero L] {R η μ τ : ℝ},
      R₀ ≤ R → η ≤ η₀ → |μ-kappaConst d| ≤ δ →
      let kc := Crude.dyadicCutoff ς ζ R
      ∀ (D : DrawScales d L q l R w ς ζ η μ kc)
        (K K' : Cells d L R w) {I B O : Region d L}
        {κ κ' : Type} [Fintype κ] [Fintype κ'] {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
        (A : ExteriorBoxes l I) (A' : ExteriorBoxes l B)
        (T : Finset (Region d L))
        (s : Side I τ (selection A.family T) ι κ) (r : Side B τ A'.family ι' κ')
        (H : Region d L) (sep : JointState.Separated R w I B),
      (∀ D ∈ A.family, ∀ z ∈ surfaceCubes d q O, (D ∩ cube q z).Nonempty → D ∈ T) →
      H ⊆ surfaceCubes d q O → drawSurface R w q O I → drawSurface R w q O B →
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      ∃ i : SpinGrid.Index w,
        hotMean s r D.spin K K' (SpinGrid.spin_unit w i) sep q l H μ +
          sideMean r I B K' (SpinGrid.spin w i) ς η μ kc l ≤
          priceAfterCut s K O H ς ζ η q + sideBudget r K' O ς ζ η 24 q kc := by
  obtain ⟨e,b,a,he,hb,ha,h⟩ := ForcedFull.selected_estimate d hw hς hs hζ hζw
  refine ⟨e,b,a,he,hb,ha,?_⟩
  intro L q l _ R η μ τ hR hη hμ kc D K K' I B O κ κ' _ _ ι ι' _ _ _ _ A A' T s r H sep hT hH hi hj hτ h₁ h₂
  have hd : 2^Crude.dyadicCutoff ς ζ R ∣ L := D.spin.divides
  obtain ⟨hint,_,_,hupper⟩ := (h hR hη hμ D.size D.geometry.2.2.1 D.lower D.upper
    hd A T s K O H hT hi.1 hi.2.1 hi.2.2 hH).2 hτ
  let F (i : SpinGrid.Index w) :=
    hotMean s r D.spin K K' (SpinGrid.spin_unit w i) sep q l H μ
  let G := sideIntegral r K' I B ς μ η kc l
  have hf : (SpinGrid.law w).mean F ≤ priceAfterCut s K O H ς ζ η q := by
    refine le_trans ?_ hupper
    exact Law.mean_le _ fun i _ => hot_integral D K K' s r H sep
      (fun D hD => A.boxes D (Finset.mem_filter.mp hD).1) A'.boxes hτ h₁ h₂ i (hint i)
  have hg : (SpinGrid.law w).mean G ≤ sideBudget r K' O ς ζ η 24 q kc :=
    reference_mean D K' s A' r sep hτ hj
  obtain ⟨i,hi'⟩ := GlueAverage.choose_spin w (fun i => (F i,G i))
  exact ⟨i,hi'.trans (add_le_add hf hg)⟩

end ExactHubbard.Coherent.Thin
