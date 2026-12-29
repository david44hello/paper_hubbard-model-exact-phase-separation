-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HeatSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb

def heatPayment (d : Dim) {L q M r : ℕ} [NeZero L] (D : WeakExchange.Grid d L q)
    {ι : Type} [Fintype ι] (R C₂ : ℝ) (u : Sites d L → Kind) (Y : Heat.Family ι d L) :=
  1 / (2 * (5 : ℝ) ^ d.toNat) *
    ∑ Q ∈ Heat.hotCubesAt d L q M R C₂ u Y r, Heat.fiveEnergy d R q Y Q

set_option maxHeartbeats 1250000 in
theorem heat_power (d : Dim) {C₂₀ : ℝ} (hbase : 1 ≤ C₂₀) :
    ∃ C₂ : ℝ, C₂₀ ≤ C₂ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {b c₅ m : ℝ}
        {g : TJConf (V d L) → ℝ} {ψ : Vec d L} {P : Recorded d L n},
      3 ≤ L → 10 ≤ r → r+10 ≤ G.M → 1 ≤ G.scale U 0 → m ≤ kappaConst d + 1 →
      ∀ hu : 0 < U, b ∈ Set.Ioc (0:ℝ) (1/8) → s ∈ G.leaves →
      G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw d G.q,
      (G.cleared s t hu (Pure (d := d) ψ hn)).RecordedBy P →
      IsLocalGauge (torusGraph d.toNat L) g →
      let Y := projectedFamily (numbered P) g
      let R := polaronR d U
      let ψt := psiTildeHot G.q (Heat.hotCore d L G.q G.M R C₂ (G.phase s .full) Y r)
      heatPayment d (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) Y ≤
        Outside.weightedKinetic d R ψt Y - m * Outside.weightedOccupation ψt Y +
          nearDoublons (d := d) U (G.nearSites s) ψ / 128 := by
  let m₀ := kappaConst d+1
  have hm₀ : 0 ≤ m₀ := by have := Sec1.kappaConst_pos d; unfold m₀; positivity
  obtain ⟨C₂,R₀,h₂,hR₀,h⟩ := Heat.kinetic_gain d hm₀ hbase
  refine ⟨C₂,h₂,?_⟩
  filter_upwards [(radii d).eventually_ge_atTop R₀,
    eventually_ge_atTop (128*m₀*(10:ℝ)^d.toNat)] with U hR hU
  intro L n r inst G s b c₅ m g ψ P hL hr hrM hs hm hu hb hleaves ho hn t hP hg Y R ψt
  let f := Pure (d := d) ψ hn
  let Z := Heat.hotZone d L G.q G.M R C₂ (G.phase s .full) Y r
  have he : polaronR d (4/exchangeJ U) = R := by
    simp only [R,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have hh := h hL hr hrM G.grid (J := exchangeJ U) (by unfold exchangeJ; positivity)
    hm (by rw [he]; exact hR) (by rwa [G.exchange_width hu]) (u := G.phase s .full)
    (f := Y) (G.extra_nonneg s f) (fun _ ha hh hn' => G.hot_band hu hb hleaves ho hn t hP hg
      hr hrM ha hh hn')
  rw [he] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (G.extra_sum s f Z (G.heat_subset s r R C₂ Y)) hm₀).trans ?_
  rw [pure_D U _ hn]
  have hv := D_pos f (G.nearSites s)
  have hR1 : 1 ≤ polaronR d U ^ 2 := one_le_pow₀ (hR₀.trans hR)
  have hh' := hU.trans (le_mul_of_one_le_left hu.le hR1)
  unfold f at *
  linarith only [mul_le_mul_of_nonneg_right hh' hv]

end ExactHubbard.Layout
