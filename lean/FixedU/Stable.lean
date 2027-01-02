-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Contour
public import WeakExchange.Critical
public import WeakExchange.Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
open HubbardSurface
variable {d : Dim} {J m p ν c : ℝ} {Z : Perturbation d}

/-- The usual thermodynamic input for a bounded finite-range perturbation.
This is a separate obligation from the thermodynamic theorem at Z = 0. -/
def ThermoZ (d : Dim) : Prop :=
  ∀ J C₀ ε : ℝ, 0 < J → 0 ≤ C₀ → 0 < ε → ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∃ e : ℝ → ℝ, HasLimit d (Z.excess J) e ∧ ConvexOn ℝ (Set.Icc 0 1) e

lemma excess_zero {e : ℝ → ℝ} (ht : HasLimit d (Z.excess J) e) : e 0 = 0 := by
  have h := ht 0 ⟨le_rfl,zero_le_one⟩ side (rounded d 0)
    (fun n => ⟨side_size n, rounded_le d ⟨le_rfl,zero_le_one⟩ n⟩)
    side_top (density_rounded d le_rfl)
  have h0 : (fun n => Z.excess J (side n) (rounded d 0 n)) = fun _ => (0:ℝ) := by
    funext n
    simp [Perturbation.excess, rounded, HubbardCoexistence.excessY, NeZero.ne (side n)]
  rw [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem grand_ground (Z : Perturbation d) (J m : ℝ) (L h : ℕ) [NeZero L] :
    ∃ ψ ∈ sectorP d L h, ‖ψ‖ = 1 ∧
      grandZ Z J m h ψ / torusSites d L = Z.excess J L h - m * holeDensity d L h := by
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L h)
  refine ⟨ψ,hψ,h1,?_⟩
  change (⟪ψ, Z.ham J L ψ⟫_ℂ).re = Z.F J L h at hg
  rw [grandZ, hg, h1, Perturbation.excess, dite_eq_right (NeZero.ne L),
    HubbardCoexistence.excessY, holeDensity, ← mul_div_assoc, ← sub_div]
  ring

/-- At low hole count a positive fraction of volume has a non-full label. -/
def LowCount (d : Dim) {L q : ℕ} [NeZero L] (J ν γ : ℝ) (r : Reading d L q) : Prop :=
  ∀ h ≤ torusSites d L, holeDensity d L h ≤ cutoff d J ν →
    ∀ ψ ∈ sectorP d L h, ‖ψ‖ = 1 → ν/2 * γ * torusSites d L ≤ r.nonfull ψ

/-- Data needed from the two contour estimates at fixed J, Z and supporting
line. This isolates the shared choice of scale and the uniformity in L. -/
def Contours (Z : Perturbation d) (J ν m p : ℝ) : Prop :=
  ∃ (q M : ℕ) (c : ℝ) (a γ : ℕ → ℝ), 0 < q ∧ 0 < c ∧
    (∀ k, 0 < γ k) ∧ Tendsto (fun k => a k / γ k) atTop (𝓝 0) ∧
    ∀ k, ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      q * 4 ^ k ∣ L → ∃ r : Reading d L q, r.legal J (ν/8) M ∧
        LowCount d J ν (γ k) r ∧ ChainAt Z J m c (a k) r ∧ FloorAt Z J m p c η r

theorem pressure_of_contours {e : ℝ → ℝ} (hj : 0 < J) (hν : 0 < ν)
    (hx : cutoff d J ν ∈ Set.Icc (0:ℝ) 1) (ht : HasLimit d (Z.excess J) e)
    (hs : Supports e (cutoff d J ν) m)
    (hb : Contours Z J ν m (pressure e (cutoff d J ν) m)) :
    pressure e (cutoff d J ν) m = 0 := by
  let x := cutoff d J ν
  let p := pressure e x m
  have hp : 0 ≤ p := by
    have h := hs 0 ⟨le_rfl, zero_le_one⟩
    rw [excess_zero ht] at h
    unfold p pressure x
    linarith
  obtain ⟨q,M,c,a,γ,hq,hc,hγ,ha,hb⟩ := hb
  apply pressure_zero hν hp hc.le a γ hγ ha
  intro k η hη
  have he := ht x hx side (rounded d x) (fun n => ⟨side_size n,rounded_le d hx n⟩)
    side_top (density_rounded d hx.1)
  have hlim := he.sub ((density_rounded d hx.1).const_mul m)
  have hup := hlim.eventually (gt_mem_nhds (show e x - m*x < -p + η by unfold p pressure; linarith))
  obtain ⟨n,hd,hu,hdata⟩ := choose_multiple (show 0 < q * 4 ^ k by positivity)
    (hup.and (side_top.eventually (hb k η hη)))
  let L := side n
  let h := rounded d x n
  have hL := side_size n
  have hh := rounded_le d hx n
  have hN : 0 < (torusSites d L : ℝ) := by
    have hl : 0 < L := by have : 4 ≤ L := hL.1; omega
    unfold torusSites; positivity
  have hrho : holeDensity d L h ≤ x :=
    (div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hx.1 hN.le))
  obtain ⟨r,_,hlow,hch,hf⟩ := hdata hL hd
  obtain ⟨ψ,hψ,h1,hmin⟩ := grand_ground Z J m L h
  have hnb := hlow h hh hrho ψ hψ h1
  have hcst := contour_pure hch hf h hh ψ hψ
  rw [h1,one_pow,mul_one] at hcst
  change Z.excess J L h - m * holeDensity d L h < -p + η at hu
  rw [← hmin, div_lt_iff₀ hN] at hu
  refine ⟨r.nonfull ψ / torusSites d L, r.avgPay J ψ / torusSites d L,
    (le_div_iff₀ hN).mpr hnb, div_nonneg (r.pay_nonneg hj ψ) hN.le, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hN]
  change p * _ + c * _ ≤ _
  change p * r.nonfull ψ + c * r.avgPay J ψ ≤ grandZ Z J m h ψ + (p + a k + η) * torusSites d L at hcst
  linarith only [hcst, hu]

lemma straight_on {e : ℝ → ℝ} {x : ℝ} (hc : ConvexOn ℝ (Set.Icc 0 1) e) (hz : e 0 = 0)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hs : Supports e x m) (hp : pressure e x m = 0) :
    ∀ y ∈ Set.Icc (0:ℝ) x, e y = m * y := by
  have he : e x = m * x := (sub_eq_zero.mp hp).symm
  intro y hy
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx.2.le⟩
  refine le_antisymm ?_ (by linarith [hs y hy'])
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,hz,mul_zero]
  have hm := hc.slope_mono (x := 0) ⟨le_rfl,zero_le_one⟩ (a := y) (b := x)
    ⟨hy',h.ne'⟩ ⟨⟨hx.1.le,hx.2.le⟩,hx.1.ne'⟩ hy.2
  rw [slope_def_field,slope_def_field,hz,he,sub_zero,sub_zero,sub_zero,sub_zero,
    mul_div_cancel_right₀ _ hx.1.ne', div_le_iff₀ h] at hm
  exact hm

/-- Thresholds are chosen before the perturbation, grid depth, and state. -/
def ContourLaw (d : Dim) : Prop :=
  ∀ ν C₀ : ℝ, 0 < ν → ν < 1 → 0 ≤ C₀ →
    ∃ j ε : ℝ, 0 < j ∧ 0 < ε ∧ ∀ J : ℝ, 0 < J → J ≤ j →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e → ConvexOn ℝ (Set.Icc 0 1) e →
    ∀ m : ℝ, Supports e (cutoff d J ν) m → Contours Z J ν m (pressure e (cutoff d J ν) m)

theorem stable_of_contours (d : Dim) (ht : ThermoZ d) (hc : ContourLaw d) : StableLaw d := by
  intro ν C₀ hn hn' hC
  obtain ⟨j,ε,hj,he,h⟩ := hc ν C₀ hn hn' hC
  refine ⟨min j 1,ε,lt_min hj zero_lt_one,he,?_⟩
  intro J hJ hj' Z hZ
  obtain ⟨e,hl,hcv⟩ := ht J C₀ ε hJ hC he Z hZ
  have hx := cutoff_interior d hJ (le_min_iff.mp hj').2 hn hn'
  obtain ⟨m,hs⟩ := support_exists hcv hx
  have hz := pressure_of_contours hJ hn ⟨hx.1.le,hx.2.le⟩ hl hs
    (h J hJ (le_min_iff.mp hj').1 Z hZ e hl hcv m hs)
  exact ⟨e,m,hl, straight_on hcv (excess_zero hl) hx hs hz⟩

end FixedU
