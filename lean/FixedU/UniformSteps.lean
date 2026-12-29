-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CommonSteps
public import FixedU.RotationBase
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

/-- Construct the same pre-cut rotation on all tori, once the two
closure properties of the common polynomials have been established. -/
theorem uniform_of_compatible {d : Dim} (hb : ClosedBrackets d) (hl : ClosedLimits d) :
    Uniform d := by
  let C := max 1 (hopCap d)
  have hc : 1 ≤ C := le_max_left _ _
  obtain ⟨M,c,hM,hc',hcl,hd⟩ := depth d hc (le_max_right _ _)
  let K := max (6144*C) (2383872*C^3)
  have h1 : 6144*C ≤ K := le_max_left _ _
  have h2 : 2383872*C^3 ≤ K := le_max_right _ _
  refine ⟨c,K,M,hc',lt_of_lt_of_le (by positivity) h1,hM,?_⟩
  filter_upwards [hd,radius_growth d] with U hu hr
  obtain ⟨hn,hn',hκ,hκ',h⟩ := hu
  let N := ADHH.steps U (54*Real.pi*M)
  have ha := h.common_after hb hl Everywhere
  obtain ⟨P,hp,hP⟩ := ha.diagonal
  obtain ⟨Q,hq,hQ⟩ := ha.off
  obtain ⟨F,hf,hF⟩ := h.transform hb hl hκ' h1
  refine ⟨hn,hn',hκ,P,Q,hp,hq,F,hf,?_⟩
  intro L inst hL _
  have hlarge : 2 < L := by have := hr.1; omega
  exact ⟨h.Y L,diag (after d L U N),high (after d L U N),hP L hlarge trivial,
    hQ L hlarge trivial,h.finite_dressing L hcl h1 h2 hκ',hF L hlarge⟩

end BeforeCut

end FixedU
