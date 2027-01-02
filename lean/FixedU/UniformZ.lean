-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Stable
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

variable {d : Dim} {J x m η : ℝ} {Z : Perturbation d} {e : ℝ → ℝ}

/-- The projected energy has small grand potential per site uniformly
over all particle counts in a fixed interval of affinity. -/
theorem uniform_affine (he : HasLimit d (Z.excess J) e)
    (hx : x ≤ 1) (ha : ∀ y ∈ Set.Icc (0:ℝ) x, e y = m * y) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      (h:ℝ) ≤ x * torusSites d L →
        |Z.excess J L h - m * holeDensity d L h| ≤ η := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hseq (n : ℕ) : ∃ L h : ℕ, n ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      (h:ℝ) ≤ x * torusSites d L ∧ η < |Z.excess J L h - m * holeDensity d L h| := by
    obtain ⟨L,hf,hl⟩ := (hbad.and_eventually (eventually_ge_atTop n)).exists
    push Not at hf
    obtain ⟨hev,h,hh,hcut,hu⟩ := hf
    exact ⟨L,h,hl,hev,hh,hcut,hu⟩
  choose L h hbig hev hh hcut hstrict using hseq
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hmem (i : ℕ) : holeDensity d (L i) (h i) ∈ Set.Icc (0:ℝ) x := by
    have hL : 0 < L i := by have := (hev i).1; omega
    have hv : (0:ℝ) < torusSites d (L i) := by unfold torusSites; positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hv.le,(div_le_iff₀ hv).mpr (hcut i)⟩
  obtain ⟨y,hy,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hmem
  have hlim := he y ⟨hy.1,hy.2.trans hx⟩ (L ∘ φ) (h ∘ φ)
    (fun i => ⟨hev _,hh _⟩) (ht.comp hφ.tendsto_atTop) hd
  have bound := (hlim.sub (hd.const_mul m)).abs
  rw [ha y hy,sub_self,abs_zero] at bound
  exact hη.not_ge (ge_of_tendsto bound (Eventually.of_forall fun i => (hstrict (φ i)).le))

end FixedU
