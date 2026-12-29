-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Common
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {N j : ℕ} {U C : ℝ} {valid : ℕ → Prop}

abbrev Everywhere (_ : ℕ) := True

lemma common_hopping (d : Dim) (valid : ℕ → Prop) :
    Common (d := d) valid (fun L [NeZero L] => hops) :=
  ⟨hopSeries d,hopSeries_shapes d,fun _ _ hl _ => hopSeries_agrees hl⟩

namespace Room
variable (h : Room d U C N) (hb : ClosedBrackets d) (hl : ClosedLimits d)
include h hb hl

theorem common_input (valid : ℕ → Prop) (hj : j ≤ N+1) :
    Common (d := d) valid (fun L [NeZero L] => input d L U j) := by
  induction j with
  | zero => exact common_hopping d valid
  | succ j ih =>
    have hj' := Nat.le_of_succ_le_succ hj
    apply hl valid (fun i L [NeZero L] => stepTerm U (input d L U j) i) _
      (fun i => (ih (by omega)).term hb U i)
    intro L inst _ _
    obtain ⟨h0,hk,hr⟩ := h.valid_step L hj'
    rw [input,input_rotate]
    exact rotation_sums (h.regular_input L (by omega : j ≤ N+1)).support h0 hk hr

theorem common_after (valid : ℕ → Prop) :
    Common (d := d) valid (fun L [NeZero L] => after d L U N) :=
  h.common_input hb hl valid (le_refl (N+1))

theorem common_move {W : Systems d} (hw : Common valid W)
    (hh : ∀ L : ℕ, ∀ [NeZero L], 2 < L → valid L → Local (W L) ∧ Hermitian (W L))
    (hj : j ≤ N+1) :
    Common (d := d) valid (fun L [NeZero L] => shifted U (W L) j) := by
  induction j with
  | zero => exact hw
  | succ j ih =>
    have hj' := Nat.le_of_succ_le_succ hj
    have hg := (h.common_input hb hl valid (hj'.trans (Nat.le_succ _))).generate U
    apply hl valid (fun i L [NeZero L] => probeTerm (genAt d L U j) (shifted U (W L) j) i) _
      (fun i => (hg.power (ih (by omega)) hb i).scale (i.factorial:ℂ)⁻¹)
    intro L inst hL hv
    obtain ⟨h0,hk,hr⟩ := h.probe_small L hj'
    obtain ⟨h1,h2⟩ := hh L hL hv
    exact probe_sums (h.gen_supported L hj').locality (h.probes h1 h2 (by omega : j ≤ N+1)).loc h0 hk hr

end Room

def Probe.system (T : Probe d) : Systems d := fun L [NeZero L] => fun S => localTerm (T.recipe S.card) S

def Probe.usable (T : Probe d) (L : ℕ) : Prop :=
  ∃ i : NeZero L, Local (@Probe.system d T L i) ∧ Hermitian (@Probe.system d T L i)

lemma Probe.unique (T : Probe d) {L : ℕ} [NeZero L] {W : Family d L}
    (hr : 2*T.range < L) (ha : Agrees T.recipe W) (hz : ∀ S, T.range < S.card → W S = 0) :
    W = T.system L := by
  funext S
  by_cases h : S.card < L
  · exact ha _ h
  · have h0 : T.range < S.card := by omega
    simp [hz S h0,Probe.system,T.finite _ h0,localTerm]

theorem Room.transform (h : Room d U C N) (hb : ClosedBrackets d) (hl : ClosedLimits d)
    {K κ : ℝ} (hκ : κ ≤ 1/8) (hk : 6144*C ≤ K) :
    ∃ correction : Probe d → Series d, (∀ T, Shapes (correction T)) ∧
      ∀ L : ℕ, ∀ [NeZero L], 2 < L → Transforms (h.Y L) U K κ correction := by
  have hr (T : Probe d) : Common (d := d) T.usable
      (fun L [NeZero L] => adjustment U (T.system L) N) := by
    have hw : Common T.usable T.system := ⟨T.recipe,T.shapes,fun _ _ _ _ _ _ => rfl⟩
    exact (h.common_move hb hl hw (by rintro L inst hL ⟨_,hc⟩; exact hc) le_rfl).diff hw
  choose P hp hP using hr
  refine ⟨P,hp,?_⟩
  intro L inst hL T hr W ha hz hw hs ht
  have he := T.unique hr ha hz
  subst W
  obtain ⟨hx,hx',ht',hE,hb'⟩ := h.probe_bound hw hs hκ hk
  exact ⟨_,hP T L hL ⟨inst,hw,hs⟩,hx,hx',ht' ht,hE,hb'⟩

end BeforeCut

end FixedU
