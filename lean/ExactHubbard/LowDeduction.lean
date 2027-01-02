-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowReference
public import ExactHubbard.LowAlgebra
public import ExactHubbard.ChainParameters
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {Z : Interaction d} {a₀ U μ ρ δ b ε : ℝ} {e : ℝ → ℝ}

/-- The estimate at any support point must hold on the full space,
including superpositions of electron numbers. -/
def Floor (d : Dim) : Prop :=
  ∀ Z : Interaction d, ∀ U a₀ : ℝ, ∀ e, ∀ ρ μ δ : ℝ,
    0 < U → Z.Limit U a₀ e → supportLine (domain d U) e ρ μ → 0 < δ →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ ψ : Vec d L, ‖ψ‖ = 1 →
      -(μ*ρ-e ρ+δ) * volume d U L ≤ grand Z U a₀ μ Finset.univ 0 ψ

theorem low_from_estimates
    (hcost : ∀ U C₀ ε : ℝ, 0 < U → 0 ≤ C₀ →
      ∀ Z : Interaction d, Z.Bounds U C₀ ε → CostControl Z U C₀ ε)
    (hfloor : Floor d) (hlow : LowLaw d) : LowLineLaw d := by
  intro C₀ B hC₀ hB
  let B' := max B (kappaConst d+1)
  have hB' : 1 ≤ B' := hB.trans (le_max_left _ _)
  have hB₀ : 0 < B' := zero_lt_one.trans_le hB'
  obtain ⟨C,hC,hl⟩ := hlow C₀ B' hC₀ hB'
  refine ⟨2*C,1/16,by positivity,by norm_num,?_⟩
  intro b hb
  have hρ : 0 < lower d b := mul_pos hb.1 (Sec1.rhoStarConst_pos _)
  have hk := Sec1.kappaConst_pos d
  let ζ := min 1 (kappaConst d)
  obtain ⟨ε₀,hε,hcontrol⟩ := contact_control (d := d) hC₀.le hb (lt_min zero_lt_one hk)
  refine ⟨min ε₀ 1,lt_min hε zero_lt_one,?_⟩
  filter_upwards [hl,hcontrol,(Layout.radii d).eventually_ge_atTop 1,
    small_cost d (half_pos hρ),Remove.few d C₀ B' hC₀ hB₀,eventually_ge_atTop (4:ℝ)]
    with U hlowU hsc hr hsm hf hu
  have hp : 0 < U := by linarith
  intro ε hε' Z hZ H q hq δ hd
  have he : ε ∈ Set.Icc (0:ℝ) 1 := ⟨hε'.1,hε'.2.trans (min_le_right _ _)⟩
  have hm := (hsc ε ⟨hε'.1,hε'.2.trans (min_le_left _ _)⟩ Z
    (hcost U C₀ ε hp hC₀.le Z hZ) H).2.1
  have hm' : H.m' ∈ Set.Icc (0:ℝ) B' := by
    have h₁ : ζ ≤ 1 := min_le_left _ _
    have h₂ : ζ ≤ kappaConst d := min_le_right _ _
    have ht : |H.m'-kappaConst d| ≤ ζ := hm
    exact ⟨by linarith only [(abs_le.mp ht).1,h₂],
      le_trans (by linarith only [(abs_le.mp ht).2,h₁] : H.m' ≤ kappaConst d+1)
        (le_max_right _ _)⟩
  let η := min 1 (min (δ/2) (lower d b/2))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (half_pos hd) (half_pos hρ))
  have hη₁ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ lower d b/2 := (min_le_right _ _).trans (min_le_right _ _)
  have href := low_reference hu hr H.limit H.left hρ hη hη₂ (hsm ε he)
    (by
      filter_upwards [hZ.2.2] with L hA
      intro inst heven p hL
      exact hf ε he Z L heven.2 (hA heven) H.a₀ H.m' hm' p hL (fun _ => 1)
        (fun _ => ⟨zero_le_one,by linarith only [hu]⟩))
    (hfloor Z U H.a₀ H.E _ _ _ hp H.limit H.left (half_pos hη))
  filter_upwards [href,hlowU ε he Z hZ H.a₀ H.limit.1 q hq] with L htrial ha
  intro inst heven hdiv O ho P hP κ hκ f
  obtain ⟨p,hpL,hle,φ,hφ,hholes⟩ := htrial heven
  have hP' : ProductLaw (d := d) P B' := by
    obtain ⟨w,hw,ht,hw'⟩ := hP
    exact ⟨w,fun j i => ⟨(hw j i).1,(hw j i).2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩,ht,hw'⟩
  have hh := ha heven hdiv O ho P hP' H.m' hm' p hpL κ hκ f φ η ⟨hη.le,min_le_left _ _⟩ hφ
  have hneg : -H.p+(H.m-H.m')*lower d b-η ≤ -p := by
    unfold Contacts.p
    linarith only [hle,H.right.2 _ H.left.1]
  exact low_transfer hp H hη (by linarith only [hη₁]) hC he.1
    (lt_of_lt_of_le (by norm_num) hq) hneg hholes hh

end ExactHubbard.Leaf
