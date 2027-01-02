-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarReference
public import ExactHubbard.PlanarAverage
public import ExactHubbard.WidePay
public import ExactHubbard.PlanarEmpty
public import ExactHubbard.ReferenceRegime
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

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

open FixedU.Marginal Join Restore
variable {p₁ l₁ : ℕ} [NeZero p₁] {e d B v σ M₀ C₀ U ε x : ℝ}

set_option maxHeartbeats 1600000 in
lemma Moves.kinetic {f g : Family (Fin n) L} {t : Sites .d2 L} (h : Moves t f g) (R : ℝ) :
    R^2 * WeakExchange.kinetic .d2 Finset.univ g = R^2 * WeakExchange.kinetic .d2 Finset.univ f := by
  rw [← Coherent.kinetic_register,← Coherent.kinetic_register,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c,hc,hg⟩ := h i
  let φ := fun y => f y i
  let χ : Sites .d2 L → ℝ := fun _ => 1
  have h1 := weightedKinetic_smul (R := R) hc χ (translateWaveC t φ)
  have h2 := weightedKinetic_translateWaveC_shift R t χ χ (fun _ => rfl) φ
  exact (Outside.weightedKinetic_one (d := .d2) (L := L) R (fun x => g x i)).symm.trans
    ((congrArg (Outside.weightedKinetic .d2 R χ) hg).trans
    (h1.trans (h2.trans (Outside.weightedKinetic_one (d := .d2) (L := L) R φ))))

lemma price_empty {B N V ρ b η v F : ℝ}
    (hV : 0 ≤ V) (hρ : 0 < ρ) (hb : 0 < b) (hη : 2*η ≤ b*ρ) (hv : v ≤ b*ρ)
    (hn : (1-9*b)*ρ*V ≤ N) (hB : B ≤ v*V)
    (h : ρ*F ≤ (ρ+2*η)*V + B - N) : F ≤ 12*b*V := by
  apply le_of_mul_le_mul_left _ hρ
  linarith only [hn,h,hB,mul_le_mul_of_nonneg_right hv hV,mul_le_mul_of_nonneg_right hη hV,
    mul_nonneg (mul_pos hb hρ).le hV]

set_option maxHeartbeats 2700000 in
theorem price_reference {Z : Interaction .d2} {P : Contacts Z U b}
    (A : HighState P C₀ ε σ e M₀ B x L) (hr : R = polaronR .d2 U)
    (H : RefSetup D W K (kappaConst .d2) μ τ η cT c₀ d δ e ξ (2*B) v)
    (M : RefMesh L p l q W R μ τ w η cT c₀ d δ e)
    (M' : RefMesh L p₁ l₁ q W R μ τ w η cT c₀ d δ e)
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    (hb : 0 < b) (hv : 0 ≤ v) (hv' : v ≤ b*rhoStarConst .d2)
    (hη : 2*η ≤ b*rhoStarConst .d2)
    {g : TJConf (V .d2 L) → ℝ} (hg : IsLocalGauge (torusGraph 2 L) g)
    {a : V .d2 L → Occupation .d2 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d2) t (a t)) :
    ReferencePrices p p₁ l l₁ q W K τ η (12*b) v v
      (fun t => projectedFamily (movedRecord (numbered A.r) (hu t)) g) := by
  let f := projectedFamily (numbered A.r) g
  let y := fun t => projectedFamily (movedRecord (numbered A.r) (hu t)) g
  let J := (Finset.univ : Region .d2 L)
  let N := vol .d2 R J
  have hr0 := zero_lt_one.trans_le H.radius
  have hU := A.allowed.pos
  have hL := H.even.1
  have hmove (t) : Moves t f (y t) :=
    moves_of_numbered H.even hg (hu t) (numbered A.r) (numbered_sectors _ _)
  have hn (t) : nsq (y t) = 1 := projected_unit (d := .d2) (g := g) (L := L) hg.sq_one _
  have hcount (t) : occupation .d2 J (y t) = A.f.avg (localVacancies Finset.univ) :=
    shifted_occupation H.even hU A.recorded hg hu t
  have hV : N = volume .d2 U L := by unfold N J; rw [GlueAverage.vol_univ,hr]; rfl
  have hn0 : 0 < N := GlueAverage.volume_pos .d2 L hr0
  have hload (t) : R^2*kinetic .d2 J (y t) + 2*occupation .d2 J (y t) ≤ 2*B*N := by
    have hx : R^2*kinetic .d2 J f + occupation .d2 J f ≤ B*N := by
      unfold N; rw [hr]; exact A.load hg
    have hocc : occupation .d2 J f = A.f.avg (localVacancies Finset.univ) :=
      numbered_vacancy hL hU A.recorded hg
    rw [hcount,← hocc,(hmove t).kinetic]
    linarith only [hx,mul_nonneg (sq_nonneg R) (Crude.kinetic_nonneg .d2 J f)]
  have he (t) : surfaceEnergy .d2 R (kappaConst .d2) J (y t) ≤ e*N := by
    rw [hr,hV]
    exact (pull_energy (d := .d2) (g := g) hL hU hg (hu t) (numbered A.r) _).trans_le (A.energy hg)
  have hbad (t) := (reference_charges H M hcb (hn t) (hload t) (he t)).1
  have hD (t) := (reference_charges H M' hcb (hn t) (hload t) (he t)).2
  have hocc (t) : (1-9*b)*rhoStarConst .d2*N ≤ occupation .d2 J (y t) := by
    rw [hcount]
    apply (le_div_iff₀ hn0).mp
    rw [hV]; exact A.lower
  have hem (t) : measureOn p l K τ η true (y t) J ≤ 12*b*N :=
    price_empty hn0.le (Sec1.rhoStarConst_pos .d2) hb hη hv'
      (hocc t) (hbad t) (empty_bound hr0 H.width H.thresh.le K τ p l (hn t))
  have hl := Nat.le_of_dvd (NeZero.pos L) D.divides
  exact ⟨fun _ hi => mean_on_enlarged hr0 D.positive D.divides M.cells (M.fine.trans hl) H.grid
            H.offset hmove (by positivity) true hem hi,
    fun _ hi => mean_on_enlarged hr0 D.positive D.divides M.cells (M.fine.trans hl) H.grid
            H.offset hmove hv false hbad hi,
    fun _ hi => mean_discrepancy hr0 D.positive D.divides M'.cells (M'.fine.trans hl) hmove hD hi⟩

end PlanarCost

end ExactHubbard.Coherent
