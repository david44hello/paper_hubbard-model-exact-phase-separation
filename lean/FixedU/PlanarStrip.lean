-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceLoad
public import FixedU.CubeCharge
public import FixedU.PlanarRead
public import WeakExchange.LabelLocal
public import WeakExchange.CrudeApplyCap
public import WeakExchange.GlueAverageLocal
public import SquareTJ.Joining2D
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange
open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open SquareTJ.Statements2D

namespace Marginal.PlanarStrip

variable {L q l n : ℕ} [NeZero L]
  {R s ζ w C c₀ e C₂ B : ℝ}


/-- The R-neighborhood needed in Theorem 3.1 stays inside 5Q. -/
lemma cutoff_support (D : Grid .d2 L q)
    (hr : 4*R ≤ (q:ℝ)) {z : Sites .d2 L} (hz : z ∈ corners .d2 L q) :
    thicken .d2 R (Finset.univ.filter fun x => chiHatQ q z x ≠ 0) ⊆
      Absorb.fiveCube .d2 L q z := by
  have hq := D.positive
  have hE : (enlarged .d2 L q z).Nonempty :=
    ⟨z, Outside.cube_subset_enlarged hz (Whitney.self_mem_cube hq z)⟩
  refine Finset.Subset.trans ?_ (Outside.thicken_subset_five D hz (le_refl (q:ℝ)))
  intro x hx
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  have hn : chiHatQ q z y ≠ 0 := (Finset.mem_filter.mp hy).2
  have hy' := lt_of_not_ge (mt (chiHatQ_eq_zero_of_far hq (Q := z) (x := y)) hn)
  obtain ⟨a,ha,hea⟩ := Whitney.exists_mem_torusDist hE x
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x,a,ha,?_⟩
  rw [← hea]
  have hd := (abs_le.mp (Whitney.abs_torusDist_sub_le (enlarged .d2 L q z) x y)).2
  linarith only [hd,hy',hxy,hr]

/-- Term (iii), after cancelling the external R². Works on either
surface and directly on the whole auxiliary Hilbert space. -/
theorem layer_mean {Ω H : Type} [Fintype Ω] [NormedAddCommGroup H]
    {π : Law Ω} {I : Ω → Region .d2 L}
    {wall : Ω → Sites .d2 L → Sites .d2 L → Prop}
    [∀ a, DecidableRel (wall a)]
    (h : Crude.SurfaceCellLaw .d2 π I wall C s R l)
    (hs : 0 < s) (hr : 0 < R) (hz : 0 ≤ ζ)
    (Y : Region .d2 L) (f : TJConf (Sites .d2 L) → H) :
    π.mean (fun a => occupation .d2
      (Crude.crudeLayer .d2 (I a) Y (5*ζ*R)) f) ≤
      (5*C/s)*ζ * occupation .d2 Y f := by
  let A := fun a => Crude.crudeLayer .d2 (I a) Y (5*ζ*R)
  have hA (a : Ω) : occupation .d2 (A a) f =
      ∑ x ∈ Y, Exclusion.siteWt f x *
        (if x ∈ A a then (1:ℝ) else 0) := by
    rw [Crude.occupation_eq_sum_siteWt]
    have sub : A a ⊆ Y := Crude.crudeLayer_subset_right (I a) Y _
    rw [← Finset.sum_subset sub]
    · exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx,mul_one]
    · intro x _ hx
      rw [ite_eq_right hx,mul_zero]
  change π.mean (fun a => occupation .d2 (A a) f) ≤ _
  simp_rw [hA]
  rw [Law.mean_sum,Crude.occupation_eq_sum_siteWt,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Law.mean_scale,mul_comm (Exclusion.siteWt f x)]
  refine mul_le_mul_of_nonneg_right ?_ (Crude.siteWt_nonneg f x)
  refine (Crude.mean_mem_crudeLayer_le π I Y h.C_geo_nonneg hs hr
    (by positivity : 0 ≤ 5*ζ*R) (h.layer_prob x)).trans_eq ?_
  field_simp

lemma kinetic_five (R : ℝ) (q : ℕ) (z : Sites .d2 L)
    (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n) :
    ∑ i, cubeKineticC R q (ψ.waves g i) z =
      R^2 * kinetic .d2 (Absorb.fiveCube .d2 L q z)
        (amplitudes g ψ.ψ) := by
  unfold cubeKineticC
  rw [← Finset.mul_sum]
  exact congrArg (fun x : ℝ => R^2*x)
    (kinetic_register (Absorb.fiveCube .d2 L q z) (amplitudes g ψ.ψ))

def massCoeff : ℝ := 1 + 25 * CrudeApply.occC .d2

/-- Apply by transitivity to the RHS of prop_5_5_assembly.
Use exclusion once on a single square of side 5q. -/
theorem first_bound {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hq : 0 < q) (hL : 5*q ≤ L)
    (hr : CrudeApply.occR .d2 ≤ R) (hs : 1 ≤ (q:ℝ)/R)
    (hw : 1 ≤ w) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hz : ζ = c₀/w) (he : 0 ≤ e) (he' : e ≤ ζ)
    (hC : 0 ≤ C) (h₂ : 0 ≤ C₂)
    (z : Sites .d2 L) (D : ℝ)
    {f : TJConf (Sites .d2 L) → H} (hu : nsq f = 1) :
    let s := (q:ℝ)/R
    let Y := Absorb.fiveCube .d2 L q z
    let K := R^2 * kinetic .d2 Y f
    C/s * ((ζ+e)*(K + occupation .d2 Y f) + ζ⁻¹ * max 0 D) ≤
      2*C*(1+massCoeff)*(C₂+1)/w*s +
      (2*C*(1+massCoeff)+C*w/c₀)/s *
        (max 0 (K-C₂*s^2) + max 0 D) := by
  intro s Y K
  have hK : 0 ≤ K :=
    mul_nonneg (sq_nonneg _) (Crude.kinetic_nonneg .d2 Y f)
  have ho := CrudeApply.occC_pos .d2
  have hn : 0 ≤ massCoeff := by
    unfold massCoeff
    positivity
  refine SquareTJ.Joining2D.crude2_absorb_into_gamma2D
    (zero_lt_one.trans_le hs) hw hc hc' hz he he' hC hn h₂ hK
    (Crude.occupation_nonneg .d2 Y f) ?_ le_rfl
  let a := WeakExchange.stepBy (d := .d2) q z
    (fun _ => -((2 : ℕ) : ℤ))
  have hy : Y = cube (5*q) a :=
    WeakExchange.nearCube_eq_cube (d := .d2) (r := 2) hq hL z
  have hscale : ((5*q : ℕ):ℝ)/R = 5*s := by
    unfold s
    push_cast
    ring
  have hs' : 1 ≤ ((5*q : ℕ):ℝ)/R := by
    rw [hscale]
    change 1 ≤ s at hs
    linarith
  have h := CrudeApply.occupation_cube (d := .d2)
    (by omega : 3 ≤ L) hL hr hs' a f
  rw [← hy,hu,mul_one,hscale] at h
  change occupation .d2 Y f ≤ K + CrudeApply.occC .d2 * (5*s)^2 at h
  unfold massCoeff
  nlinarith only [h,sq_nonneg s,mul_nonneg ho.le hK]

/-- Reference-side absorption retains exactly the normalized
translation mean of the positive excess. -/
theorem reference_bound
    {g : TJConf (V .d2 L) → ℝ}
    {u : V .d2 L → Occupation .d2 L → ℝ}
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d2) t (u t))
    (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hz : 0 < ζ)
    (he : 0 ≤ e) (hw : 0 < w) (he' : ζ+e ≤ 2/w)
    (φ : Recorded .d2 L n)
    (hφ : Reference.load R Finset.univ g φ ≤
      B * vol .d2 R (Finset.univ : Region .d2 L))
    (z : Sites .d2 L) (D : Sites .d2 L → ℝ) :
    let s := (q:ℝ)/R
    let Y := Absorb.fiveCube .d2 L q z
    let π := Outside.unifSiteLaw .d2 L
    π.mean (fun t => C/s * ((ζ+e) *
      Reference.load R Y g (φ.shift hu t) + ζ⁻¹ * D t)) ≤
      (50*C*B/w + C/ζ * π.mean (fun t => D t/s^2)) * s := by
  intro s Y π
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr hq) hr
  have hv : vol .d2 R Y ≤ (5:ℝ)^2 * s^2 := by
    simpa only [Y,s,Absorb.fiveCube,Dim.toNat,
      show (2*2+1:ℕ) = 5 from rfl,Nat.cast_ofNat] using
      GlueAverage.vol_nearCube (d := .d2) hr
        (Nat.le_of_dvd (NeZero.pos L) hd) 2 z
  have hb := (Reference.average_load (d := .d2) hg hu Y φ hφ).trans
    (mul_le_mul_of_nonneg_left hv hB)
  have h := (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ζ+e by positivity)).trans
    (mul_le_mul_of_nonneg_right he'
      (by positivity : 0 ≤ B*((5:ℝ)^2*s^2)))
  have hD : π.mean (fun t => D t/s^2) = (s^2)⁻¹ * π.mean D := by
    simp only [div_eq_inv_mul,Law.mean_scale]
  rw [hD,Law.mean_scale,Law.mean_add,Law.mean_scale,Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add h (le_refl (ζ⁻¹ * π.mean D)))
    (div_nonneg hC hs.le)).trans_eq ?_
  field_simp
  ring

end Marginal.PlanarStrip
end FixedU
