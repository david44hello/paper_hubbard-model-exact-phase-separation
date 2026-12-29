-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Transfer
public import FixedU.Decay
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
variable {d : Dim}

lemma scaling (d : Dim) {U : ℝ} (hu : 0 < U) :
    critical d U * polaronR d U ^ d.toNat = rhoStarConst d := by
  have hp := HubbardSurface.polaronR_pos d hu
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [critical, Real.rpow_neg hp.le, hd, Real.rpow_natCast, mul_assoc,
    inv_mul_cancel₀ (pow_pos hp _).ne', mul_one]

lemma rescale_line {E : ℝ → ℝ} {U ν b : ℝ} (hu : 0 < U) (hn : 0 < ν)
    (hb : b ≤ ν / 8) (hs : Straight E (lower d b) (upper d b)) :
    Affinity d U ν (physicalEnergy d U E) := by
  obtain ⟨m,p,h⟩ := hs
  let R := polaronR d U
  let D := R^d.toNat
  let T := R^2 * D
  have hv : 0 < D := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have hr := HubbardSurface.Sec1.rhoStarConst_pos d
  refine ⟨m*D/T, p/T, fun δ hδ => ?_⟩
  have hlo := mul_le_mul_of_nonneg_right hδ.1 hv.le
  have hhi := mul_le_mul_of_nonneg_right hδ.2 hv.le
  have hx : critical d U * D = rhoStarConst d := scaling d hu
  rw [mul_assoc, hx] at hlo
  rw [mul_assoc (1-ν), hx] at hhi
  have hd : δ * D ∈ Set.Icc (lower d b) (upper d b) :=
    ⟨(mul_le_mul_of_nonneg_right (by linarith : b ≤ ν) hr.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (by linarith : 1-ν ≤ 1-8*b) hr.le)⟩
  change E (δ*D)/T = _
  rw [h _ hd]
  ring

/-- The physical stability conclusion needs the effective rotation and
the exact affine interval for the class of transformed interactions. -/
theorem stability_of_effective (effective : EffectiveLaw d) (affine : EffectiveAffinity d) :
    StabilityLaw d := by
  obtain ⟨C₀,C,hc₀,hc,K,hK,rot⟩ := effective
  obtain ⟨b₀,hb₀,lines⟩ := affine C₀ hc₀
  intro ν hn _ r hr
  let b := min (ν/8) b₀
  have hb : b ∈ Set.Ioc (0:ℝ) b₀ := ⟨lt_min (by positivity) hb₀.1, min_le_right _ _⟩
  obtain ⟨ε₀,he₀,hline⟩ := lines b hb
  let η := (ε₀/2) / K r
  have hk := hK r
  have he : 0 < η := div_pos (half_pos he₀) hk
  have hprod : K r * η = ε₀ / 2 := mul_div_cancel₀ _ hk.ne'
  have hz := zSmall.const_mul C
  rw [mul_zero] at hz
  obtain ⟨u,hu⟩ := eventually_atTop.1
    (rot.and (hline.and (hz.eventually (gt_mem_nhds (half_pos he₀)))))
  refine ⟨max 1 u, η, lt_of_lt_of_le zero_lt_one (le_max_left _ _), he, ?_⟩
  intro U hU W hW
  have hp := zero_lt_one.trans_le ((le_max_left _ _).trans hU)
  obtain ⟨⟨Y,hy,hz'⟩,hE,hsmall⟩ := hu U ((le_max_right _ _).trans hU)
  obtain ⟨Z,hZ,hY⟩ := hz' r hr η he.le W hW
  have hη : C*(Real.log U)^4/U + K r * η ∈ Set.Icc (0:ℝ) ε₀ := by
    change C * (Real.log U ^ 4 / U) < ε₀ / 2 at hsmall
    rw [hprod, mul_div_assoc]
    exact ⟨by positivity, by linarith⟩
  obtain ⟨a₀,E,hlim,hseg⟩ := hE _ hη Z hZ
  exact ⟨_, transfer_limit hp hy hY hlim, rescale_line hp hn (min_le_left _ _) hseg⟩

theorem exact_of_effective (effective : EffectiveLaw d) (affine : EffectiveAffinity d) :
    ExactLaw d := exact_of_stability (stability_of_effective effective affine)

end ExactHubbard
