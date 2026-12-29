-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LocalTrace
public import ExactHubbard.TwoSides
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

open FixedU.Swap
variable {d : Dim} {L : ℕ} [NeZero L] {P : Occupation d L}
  {s : SignRule (V d L × Fin 2)} {g : Occupation d L → ℝ}
  {T : Op d L} {S A : SetOfSites d L}

lemma extend_local (h : LocalOn S T) (hs : S ⊆ A) : LocalOn A T := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | gen hx hy => exact .gen (hs hx) (hs hy)
  | add _ _ h k => exact .add h k
  | sub _ _ h k => exact .sub h k
  | neg _ h => exact .neg h
  | smul c _ h => exact .smul c h
  | mul _ _ h k => exact .mul h k

lemma natural_local (hs : LocalSigns P s) (hg : Gauge s g)
    (hp : ∀ x ∈ S, ∀ i, (x,i) ∈ P) (ht : LocalOn S T) : Natural P g T := by
  induction ht with
  | zero => exact Natural.zero P g
  | one => exact Natural.one P g
  | @gen a b ha hb => exact bilinear hs hg (hp a.1 ha a.2) (hp b.1 hb b.2)
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | neg _ h => simpa only [zero_sub] using (Natural.zero P g).sub h
  | smul c _ h => exact h.smul c
  | mul _ _ h k => exact h.mul k

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Finset ι} {σ : SignRule ι} {u : Finset ι → ℝ}

/-- Put the first region of the first copy and the complementary
region of the second in one Fock space, retaining all other modes.
The input need not be a product of the two copies. -/
def cross (p : Finset ι) (u : Finset ι → ℝ) (F : Finset ι → Finset ι → ℂ)
    (Y : Finset ι) : Fock ι :=
  WithLp.toLp 2 fun X => (u X:ℂ) * (u (patch p X Y):ℂ) * (u (patch p Y X):ℂ) *
    F (patch p X Y) (patch p Y X)

lemma cross_swap (p : Finset ι) (u : Finset ι → ℝ)
    (F : Finset ι → Finset ι → ℂ) (Y : Finset ι) :
    cross pᶜ u (Function.swap F) Y = cross p u F Y := by
  ext X
  simp only [cross,WithLp.ofLp_toLp,patch_flip,Function.swap]
  ring

lemma expand_cross (p : Finset ι) (u : Finset ι → ℝ)
    (F : Finset ι → Finset ι → ℂ) (Y : Finset ι) :
    cross p u F Y = ∑ Z, splice p u (WithLp.toLp 2 (fun X => F X Z))
      (EuclideanSpace.single Z 1) Y := by
  ext X
  simp [Swap.splice,cross]
  ring

lemma cross_act {B : Module.End ℂ (Fock ι)} (hb : Natural p u B)
    (F : Finset ι → Finset ι → ℂ) (Y : Finset ι) :
    B (cross p u F Y) =
      cross p u (fun X Z => B (WithLp.toLp 2 fun W => F W Z) X) Y := by
  rw [expand_cross,map_sum,expand_cross]
  exact Finset.sum_congr rfl fun _ _ => hb _ _ _

lemma cross_inner (p : Finset ι) (hu : Gauge σ u)
    (F G : Finset ι → Finset ι → ℂ) :
    ∑ Y, ⟪cross p u F Y,cross p u G Y⟫_ℂ =
      ∑ Z, ⟪(WithLp.toLp 2 fun X => F X Z : Fock ι),WithLp.toLp 2 fun X => G X Z⟫_ℂ := by
  have hs (T : Finset ι) : (u T : ℂ) * u T = 1 := by
    rw [← Complex.ofReal_mul,hu.1,Complex.ofReal_one]
  let f (r : Finset ι × Finset ι) := ⟪F r.1 r.2,G r.1 r.2⟫_ℂ
  have h (X Y : Finset ι) :
      ⟪cross p u F Y X,cross p u G Y X⟫_ℂ = f (rearrange p (X,Y)) := by
    change _ = ⟪F (patch p X Y) (patch p Y X),G (patch p X Y) (patch p Y X)⟫_ℂ
    simp only [cross,WithLp.ofLp_toLp,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    calc
      _ = ((u X:ℂ) * u X) * ((u (patch p X Y):ℂ) * u (patch p X Y)) *
          ((u (patch p Y X):ℂ) * u (patch p Y X)) *
          (G (patch p X Y) (patch p Y X) * conj (F (patch p X Y) (patch p Y X))) := by ring
      _ = _ := by rw [hs,hs,hs]; ring
  simp only [PiLp.inner_apply,h]
  have he := (rearrange p).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [Finset.sum_comm,he,Finset.sum_comm]

end ExactHubbard.Coherent
