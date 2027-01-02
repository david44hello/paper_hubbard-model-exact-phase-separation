-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideAverage
public import ExactHubbard.WideSecond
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Geometry

lemma mean_draw (hq : 2 ≤ q) (A B : Placement L q p l → ℝ) :
    (draws .d2 L hq p l).mean (fun z => A z.1 + B (z.1.1,z.2)) =
      (section8JointLaw2D hq p l).mean A + (section8JointLaw2D hq p l).mean B := by
  rw [Law.mean_add,draws]
  have he : section8JointLaw2D (L := L) hq p l =
      (shiftLaw (quarticIsBoundedShiftLaw Dim.d2.toNat hq)).withUniform
        (PartSample Dim.d2.toNat L p l) := rfl
  rw [he]
  have hn : (Fintype.card (PartSample Dim.d2.toNat L p l):ℝ) ≠ 0 := by positivity
  simp only [Law.mean_withUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn]

theorem split_charges {n' : ℕ} {g : V .d2 L → Family (Fin n') L} (hq : 2 ≤ q) :
    let π := section8JointLaw2D hq p l (L := L)
    let ρ := Outside.unifSiteLaw .d2 L
    let O' := outerSet (gap R w) O
    drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b f g =
      (∑ Q ∈ surfaceCubes .d2 q O, π.mean (hot q p l kc K ς ζ θ a c b O Q f)) +
      ∑ Q ∈ surfaceCubes .d2 q O, ρ.mean fun t =>
        π.mean (cold q p l kc K ς ζ θ c b O' Q (g t)) := by
  intro π ρ O'
  let X := surfaceCubes .d2 q O
  let A := fun x => ∑ Q ∈ X, hot q p l kc K ς ζ θ a c b O Q f x
  let B := fun x => ρ.mean fun t => ∑ Q ∈ X, cold q p l kc K ς ζ θ c b O' Q (g t) x
  have he (z : GlueAverage.Draw .d2 L q p l) :
      ρ.mean (fun t => firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
        secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (g t)) =
        A z.1 + B (z.1.1,z.2) := by
    rw [Law.mean_add,Law.mean_const]
    have hl : left O z = snap O z.1 := snapped_eq ..
    have hr : right (gap R w) O z = snap O' (z.1.1,z.2) := snapped_eq ..
    rw [hl,hr]
    rfl
  refine (congrArg (draws .d2 L hq p l).mean (funext he)).trans ((mean_draw hq A B).trans ?_)
  refine congrArg₂ (· + ·) (Law.mean_sum π X (fun Q => hot q p l kc K ς ζ θ a c b O Q f)) ?_
  let F := fun Q t => cold q p l kc K ς ζ θ c b O' Q (g t)
  refine (Law.means_commute π ρ (fun x t => ∑ Q ∈ X, F Q t x)).trans ?_
  refine Eq.trans ?_ (Law.mean_sum ρ X (fun Q t => π.mean (F Q t)))
  exact congrArg ρ.mean (funext fun t => Law.mean_sum π X (fun Q => F Q t))


def fringe := 1 + 4*shellCoeff .d2

variable {C₁ Cw : ℝ}

structure Rates (C₁ Cw a c b B C C₂ w c₀ ζ E F G : ℝ) : Prop where
  area : firstArea a c C C₂ + refArea c C B + fringe ≤ C₁
  first : c*E ≤ C₁
  empty : refEmpty c E ≤ C₁
  high : firstHigh a c b C w c₀ F G ≤ Cw
  bad : refBad b c F G ≤ Cw
  defect : c*(C/ζ) ≤ Cw

lemma sum_costs {ι : Type} (X : Finset ι) {s u v r h : ℝ}
    (H T V γ : ι → ℝ) (hs : 0 < s) (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hV : ∀ i, 0 ≤ V i) (hγ : ∀ i, 0 ≤ γ i)
    (ht : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G)
    (hh : h ≤ fringe/w)
    (hH : ∀ i ∈ X, H i ≤ firstArea a c C C₂/w*s + (c*E)/s*V i +
      firstHigh a c b C w c₀ F G/s*min (γ i) (s^2))
    (hT : ∀ i ∈ X, T i ≤
      (refArea c C B/w + refEmpty c E*u + refBad b c F G*v + c*(C/ζ)*r)*s) :
    (∑ i ∈ X, H i) + (∑ i ∈ X, T i) + h*((X.card:ℝ)*s) ≤
      (C₁/w+C₁*u+Cw*v+Cw*r)*s*(X.card:ℝ) + C₁/s*(∑ i ∈ X, V i) +
        Cw/s*(∑ i ∈ X, min (γ i) (s^2)) := by
  have he : h*((X.card:ℝ)*s) = ∑ _ ∈ X, h*s := by
    rw [Finset.sum_const,nsmul_eq_mul]; ring
  let A := C₁/w+C₁*u+Cw*v+Cw*r
  have he' : A*s*(X.card:ℝ) = ∑ _ ∈ X, A*s := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold A at he'
  rw [he,he',Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have ha := div_le_div_of_nonneg_right ht.area hw.le
  rw [add_div,add_div] at ha
  have hb := mul_le_mul_of_nonneg_right (show
      firstArea a c C C₂/w + (refArea c C B/w + refEmpty c E*u + refBad b c F G*v + c*(C/ζ)*r) + h ≤ A by
    unfold A
    linarith only [ha,hh,mul_le_mul_of_nonneg_right ht.empty hu,
      mul_le_mul_of_nonneg_right ht.bad hv,mul_le_mul_of_nonneg_right ht.defect hr]) hs.le
  have hx := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.first hs.le) (hV i)
  have hy := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.high hs.le)
    (le_min (hγ i) (sq_nonneg s))
  unfold A at hb
  linarith only [hb,hx,hy,hH i hi,hT i hi]

lemma absorb {s P ε U D T V z t x : ℝ} (h : -P*U - ε*V ≤ D+T+z)
    (h' : T+z ≤ t+s+x) :
    -P*U - ε*V - t - s - x ≤ D := by linarith only [h,h']

end PlanarCost

end ExactHubbard.Coherent
