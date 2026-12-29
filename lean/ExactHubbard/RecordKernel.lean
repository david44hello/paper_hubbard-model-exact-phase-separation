-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EraseSeparate
public import ExactHubbard.GaugeSectors
public import WeakExchange.JointHoleNumber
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {n : ℕ} {f : Ensemble d L} {r : Recorded d L n}

lemma record_avg (A : Region d L) (hr : f.RecordedBy r) (W : Op d L) :
    ∑ i, expect W (twoRecords A f i) = ∑ j, expect W (r.ψ j) := by
  rw [recorded_mean hr]
  have hh : Disjoint A Aᶜ := Finset.disjoint_right.mpr fun _ hx => Finset.mem_compl.mp hx
  unfold FullIdx OuterIdx
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [record_both hh (by simp),← Finset.sum_attach Aᶜ.powerset]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_attach A.powerset
    (fun D => expect W (erase (d := d) A D (erase (d := d) Aᶜ j.val (f.v i))))

lemma record_complex (A : Region d L) (hr : f.RecordedBy r) (W : Op d L) :
    ∑ i, ⟪twoRecords A f i,W (twoRecords A f i)⟫_ℂ = ∑ j, ⟪r.ψ j,W (r.ψ j)⟫_ℂ := by
  apply Complex.ext
  · rw [Complex.re_sum,Complex.re_sum]
    exact record_avg A hr W
  have he := record_avg A hr (Complex.I • W)
  simp only [expect,LinearMap.smul_apply,inner_smul_right,Complex.I_mul_re,Finset.sum_neg_distrib,
    neg_inj] at he
  rw [Complex.im_sum,Complex.im_sum]
  exact he

lemma record_entries (A : Region d L) (hr : f.RecordedBy r) (X Y : Occupation d L) :
    (∑ i, ⟪twoRecords A f i X,twoRecords A f i Y⟫_ℂ) =
      ∑ j, ⟪r.ψ j X,r.ψ j Y⟫_ℂ := by
  let W : Op d L := (innerₛₗ ℂ (EuclideanSpace.single Y 1)).smulRight (EuclideanSpace.single X 1)
  have h (v : Vec d L) : ⟪v,W v⟫_ℂ = ⟪v X,v Y⟫_ℂ := by
    change ⟪v,⟪EuclideanSpace.single Y 1,v⟫_ℂ • EuclideanSpace.single X 1⟫_ℂ = _
    rw [inner_smul_right,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      map_one,one_mul,one_mul,RCLike.inner_apply]
  simpa only [h] using record_complex A hr W

def projectedFamily (r : Recorded d L n) (g : TJConf (V d L) → ℝ)
    (ζ : TJConf (V d L)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j => r.waves g j ζ

theorem recorded_gram (A : Region d L) (hr : f.RecordedBy r) {col : V d L → Bool} {t : ℝ}
    (hc : ∀ x y, (torusGraph d.toNat L).Adj x y → col x ≠ col y)
    (ht : t*t = 1) (hL : 1 < L)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ζ η : TJConf (V d L)) (he : (holes ζ).card = (holes η).card) :
    (∑ i, ⟪recordedAmp A col t f i ζ,recordedAmp A col t f i η⟫_ℂ) =
      ⟪projectedFamily r g ζ,projectedFamily r g η⟫_ℂ := by
  have hh := same_sector_gauge hL (single_local A hc ht) hg η ζ he.symm
  have h (a b : ℝ) (x y : ℂ) : ⟪(a:ℂ)*x,(b:ℂ)*y⟫_ℂ = ((b*a:ℝ):ℂ) * ⟪x,y⟫_ℂ := by
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]; ring
  rw [PiLp.inner_apply]
  simp only [projectedFamily,recordedAmp,WithLp.ofLp_toLp,Recorded.waves,LocalGauge.gauged,
    h,← Finset.mul_sum,hh,record_entries A hr]

end ExactHubbard.Coherent
