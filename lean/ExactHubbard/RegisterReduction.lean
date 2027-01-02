-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SurfaceRegister
public import FixedU.FlexRefReduction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Exterior (redVolume smallCosts smallKinetic)
open GlueAverage.Defect (whole whole_mean profile zone scale_one weight_bound)

def coord (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (i : ι) : CWave d L :=
  fun a => f a i

def normShadow (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) : Wave d L :=
  fun a => ‖f a‖

lemma shadow_nsq (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) :
    nsq (normShadow f) = nsq f := by simp [nsq,normShadow]

lemma shadow_occ (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (A : Region d L) :
    occupation d A (normShadow f) = occupation d A f := by simp [occupation,normShadow]

lemma sum_mass (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) :
    ∑ i, nsq (coord f i) = nsq f := by
  unfold nsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (PiLp.norm_sq_eq_of_L2 _ (f a)).symm

lemma sum_weight {q : ℕ} (D : WeakExchange.Grid d L q) (J : ℝ)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (A : Region d L) :
    (∑ i, Outside.cubeWeight D J (normWave (coord f i)) A) =
      Outside.cubeWeight D J (normShadow f) A := by
  unfold Outside.cubeWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_add_distrib,normWave_nsq,sum_mass,shadow_nsq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [normWave,normShadow,norm_norm,← Finset.mul_sum]
  rw [PiLp.norm_sq_eq_of_L2]; rfl

set_option maxHeartbeats 1700000 in
theorem family_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {J R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 2*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q →
      0 < J → R = polaronR .d3 (4/J) → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < ξ →
      0 ≤ CII → |m - R^2*μ| ≤ δ' → |R^2*μ| ≤ kappaConst .d3 + 1 →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh] (_D : Grid .d3 L q),
        fixed L q l W R δ' CII →
        ∀ {ι : Type} [Fintype ι] (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq f = 1 →
        occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * vol .d3 R (Finset.univ : Region .d3 L) →
        (∑ i, labelMean .d3 L l τ (Outside.unifSiteLaw .d3 L) Finset.univ (coord f i)
          (refEnergyObs l W R μ δ τ (coord f i))) ≤
          surfaceEnergy .d3 R (m) Finset.univ f +
          (2 * redVolume C * δ + ξ) * vol .d3 R (Finset.univ : Region .d3 L) := by
  obtain ⟨C,hC,hred⟩ := Flex.proposition_4_6
  refine ⟨C,hC,?_⟩
  intro q l N _ W J R m μ δ δ' τ CII ξ hα hN hl hlq hloop hJ hr hs hd hd' he he' ht hbond hξ
    hII hsl hμ hk hc
  have hrx := hred q l N W (b := 0) (A := 0) (C_φ := 1800) (C_ψ := 4)
    hα hN hl hlq hloop hJ hr hs hd hd' he he' ht hbond hξ (by norm_num) hII
    (by norm_num) (by norm_num) hsl hk hc
  filter_upwards [hrx,eventually_ge_atTop 4] with L h hL
  intro _ _ D hfix ι inst f hn ho
  let u : Sites .d3 L → Kind := fun _ => .unread
  have hv : ∀ _ : Sites .d3 L, (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  have hb (i : ι) := h D (u := u) hfix (whole L) (fun _ => 1) (fun _ => 0) hv
    (by simp) (by simp) ∅ (Finset.empty_subset _) (by
      intro I hi
      have hI : I = ∅ := by by_contra hne; simp [whole,hne] at hi
      simp [hI,rim,boundary])
    (by simp [profile]) (by simp) (by simp)
    (by intro z a; simp only [profile]; norm_num; positivity) (by simp)
    (f := coord f i) (fun _ _ _ _ => trivial)
  have h0 (i : ι) : Outside.weightedKinetic .d3 R (fun _ => 0) (coord f i) = 0 := by
    simp [Outside.weightedKinetic,Outside.weightedOrdCost]
  have h0' (i : ι) : Outside.weightedOccupation (fun _ => 0) (coord f i) = 0 := by
    simp [Outside.weightedOccupation]
  have hZ : Outside.nonVoidZone .d3 L q u = Finset.univ := zone D.positive
  let S := Outside.extNonVoidCubes .d3 L q (whole L) u
  have hw := weight_bound D hJ hr ((shadow_nsq f).trans hn) ((shadow_occ f _).trans_le ho)
    (Outside.extNonVoidCubes_subset_corners (q := q) (whole L) u)
  have hc0 (i : ι) : Outside.cubeWeight D J (normWave (coord f i)) ∅ = 0 := by
    simp [Outside.cubeWeight]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  simp only [whole_mean,hZ,Finset.compl_empty,scale_one _ hv,h0,h0',add_zero,mul_zero,sub_zero,
    active_univ hL,hc0,Finset.sum_sub_distrib,← Finset.mul_sum,sum_mass,hn,mul_one,
    sum_weight] at hh
  have hv' : (∑ i, surfaceEnergy .d3 R m Finset.univ (coord f i)) =
      surfaceEnergy .d3 R m Finset.univ f := surface_register _ f R m
  rw [hv'] at hh
  have hw0 := Outside.cubeWeight_nonneg D hJ (normShadow f) S
  have hc₁ : C * (1 + |R^2 * μ|) * δ ≤ redVolume C * δ := by
    unfold redVolume
    gcongr
  have hR : 0 < R := hr.symm ▸ polaronR_pos .d3 (by positivity)
  have hk0 := mul_le_mul hc₁ hw (by unfold S at hw0; positivity) (by
    have := Sec1.kappaConst_pos .d3
    unfold redVolume; positivity)
  unfold refEnergyObs
  linarith only [hh,hk0]

end ExactHubbard.Coherent
