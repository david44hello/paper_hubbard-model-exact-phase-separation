-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullAll
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull

open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

open MeasureTheory

theorem selected_estimate (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ τ A : ℝ},
        R₀ ≤ R → η ≤ η₀ → |μ-kappaConst d| ≤ δ →
        2*q < L → 40*w*R ≤ (q:ℝ) → w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
        2^Crude.dyadicCutoff ς ζ R ∣ L →
        ∀ {I : Region d L} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
          (B : ExteriorBoxes l I) (T : Finset (Region d L)) (s : Side I τ (B.family.filter (· ∈ T)) ι κ)
          (K : Cells d L R w) (O H : Region d L),
          (∀ D ∈ B.family, ∀ z ∈ surfaceCubes d q O, (D ∩ cube q z).Nonempty → D ∈ T) →
          ThickBoxes d q Iᶜ →
          (∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) →
          ExceptionMap.Localized R w q O I → H ⊆ surfaceCubes d q O →
          let kc := Crude.dyadicCutoff ς ζ R
          let ν := readMeasure I τ (B.family.filter (· ∈ T)) ι
          let f := allCost s K l q kc ς ζ η μ H
          let Q := surfaceCubes d q O \ H
          (∀ ω, (SpinGrid.law w).mean (fun i => f i ω) ≤
            s.mass ω * ((∑ t ∈ H, hotSample K q I η A (s.pair ω) t) +
              ∑ t ∈ Q, FullCharge.sampleBudget K q I η ς ζ A (s.pair ω) t)) ∧
          (0 < τ → (∀ i, Integrable (f i) ν) ∧
            Integrable (fun ω => (SpinGrid.law w).mean fun i => f i ω) ν ∧
            (∫ ω, (SpinGrid.law w).mean (fun i => f i ω) ∂ν) =
              (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ∧
            (SpinGrid.law w).mean (fun i => ∫ ω, f i ω ∂ν) ≤
              (∑ t ∈ H, hotCubePrice s K q η A t) +
                ∑ t ∈ Q, FullCharge.cubePrice s K q η ς ζ A t) := by
  obtain ⟨e,b,r,he,hb,hr,_,_,scales⟩ := dyadic_thresholds d hw hς hs hζ hζw
  refine ⟨min e (tolerance d ς ζ),b,r,lt_min he (tolerance_pos ..),hb,hr,?_⟩
  intro L q l _ R η μ τ A hR hη hm h2q hq hl hsmall hd I ι κ _ _ _ B T s K O H hT ht hp loc hH
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hη
  obtain ⟨_,_,S,sc,hh,hc⟩ := scales hR hq h2q he₁ hm hd
  have h6 : 6*w*R ≤ (q:ℝ) := by linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have g₀ := geometry_of_exteriorBoxes K B (hr.trans hR) (by linarith only [hw])
    h2q h6 hl hsmall hp
  have g : FullKeepMany.Geometry K I (B.family.filter (· ∈ T)) q l A := by
    refine ⟨g₀.hR,g₀.hw,g₀.hl,g₀.h2q,g₀.hwq,g₀.hlR,g₀.hl_ex,g₀.planes_le,?_,
      fun D hD => g₀.diam D (Finset.mem_filter.mp hD).1⟩
    intro x hx hdepth
    obtain ⟨D,hD,hxD⟩ := g₀.cover x hx hdepth
    obtain ⟨z,hz,hxz⟩ := covers_localized (by linarith only [g₀.hR] : 0 < R) g₀.q_pos
      s.nonempty loc x (Finset.mem_compl.mp hx) (by linarith only [hw,hdepth])
    exact ⟨D,Finset.mem_filter.mpr ⟨hD,hT D hD z hz ⟨x,Finset.mem_inter.mpr ⟨hxD,hxz⟩⟩⟩,hxD⟩
  refine ⟨mean_all_le s g hq hsmall S sc ht he₂ hh hc loc hH,fun hτ => ?_⟩
  obtain ⟨hi,heq⟩ := integral_mean_all s K l q H S sc hτ
  exact ⟨all_integrable s K l q H S sc hτ,hi,heq,
    mean_all_integral_le s g hq hsmall S sc ht he₂ hh hc loc hH hτ⟩

end WeakExchange.ForcedFull
