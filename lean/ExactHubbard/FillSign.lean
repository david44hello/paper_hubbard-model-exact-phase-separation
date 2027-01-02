-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockGauge
public import WeakExchange.EdgeRemovalsState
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

variable {W : Type} [Fintype W] [DecidableEq W] {x : W} {ζ η : TJConf W}

lemma unfill_one (x : W) (ζ : TJConf W) :
    holes (unfillHoles {x} ζ) = insert x (holes ζ) := by
  rw [holes_unfillHoles,Finset.union_comm]; simp

lemma unfill_emb (h : ζ x = some 0) :
    emb (unfillHoles {x} ζ) = (emb ζ).erase (x,0) := by
  ext ⟨y,i⟩
  by_cases hy : y = x
  · subst y; simp [unfillHoles,h,eq_comm]
  simp [unfillHoles,hy]

lemma orient_fill (s : SignRule W) (h : ζ x = some 0) :
    let Z := emb (unfillHoles {x} ζ)
    orient (liftSign s) (emb ζ) * jwSign (x,(0:Fin 2)) Z =
      orient (liftSign s) Z * ∏ p ∈ Z, (liftSign s).sgn p (x,0) := by
  intro Z
  have hZ : (x,0) ∉ Z := by rw [show Z = _ from unfill_emb h]; simp
  have hh : insert (x,0) Z = emb ζ := by
    rw [show Z = _ from unfill_emb h,Finset.insert_erase ((mem_emb _ _ _).mpr h)]
  rw [← hh,orient_insert _ hZ,Finset.prod_mul_distrib,← jwSign_eq_prod_stdSign,
    mul_assoc,mul_assoc,jwSign_mul_self,mul_one]

lemma column_split (s : SignRule W) (h : ζ x = some 0) :
    (∏ p ∈ emb (unfillHoles {x} ζ), (liftSign s).sgn p (x,0)) *
      (∏ y ∈ holes ζ, s.sgn y x) = colSign s x := by
  let T := (holes (unfillHoles {x} ζ))ᶜ
  have he : (∏ p ∈ emb (unfillHoles {x} ζ), (liftSign s).sgn p (x,0)) =
      ∏ y ∈ T, s.sgn y x := by
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨y,i⟩ hy
      rw [mem_emb] at hy
      exact Finset.mem_compl.mpr (by simp [hy])
    · rintro ⟨y,i⟩ hy ⟨z,j⟩ hz he
      obtain rfl : y = z := he
      rw [mem_emb] at hy hz
      simpa using hy.symm.trans hz
    · intro y hy
      rw [Finset.mem_compl,mem_holes] at hy
      obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hy
      exact ⟨(y,i),(mem_emb _ _ _).mpr hi,rfl⟩
    rintro ⟨y,i⟩ hy
    have hn : y ≠ x := by rintro rfl; simp [unfillHoles] at hy
    simp [liftSign,hn]
  have hd : Disjoint T (holes ζ) := by
    rw [Finset.disjoint_left]
    exact fun y hy hz => Finset.mem_compl.mp hy (by rw [unfill_one]; simp [hz])
  have hh : T ∪ holes ζ = Finset.univ.erase x := by
    ext y
    have hx : x ∉ holes ζ := by simp [h]
    by_cases hxy : y = x <;> simp [T,unfill_one,hxy,hx] <;> tauto
  rw [he,← Finset.prod_union hd,hh,colSign]

omit [DecidableEq W] in
lemma rem_single (s : SignRule W) (h : ζ x = some 0) :
    ∏ y ∈ holes ζ, s.sgn y x = (-1:ℝ)^(holes ζ).card * remSign s {x} ζ := by
  rw [remSign,Finset.prod_singleton,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y hy => ?_
  have hn : x ≠ y := by rintro rfl; simp [h] at hy
  rw [s.anti x y hn,neg_one_mul]

lemma filled_column (s : SignRule W) (h : ζ x = some 0) :
    (∏ p ∈ emb (unfillHoles {x} ζ), (liftSign s).sgn p (x,0)) =
      colSign s x * ((-1:ℝ)^(holes ζ).card * remSign s {x} ζ) := by
  rw [← rem_single s h,← column_split s h,mul_assoc,
    prod_mul_self_eq_one _ _ (fun y => s.sq_one y x),mul_one]

def standardGauge (ε : W → Bool) := blockGauge (stdSign W)
  (colourWeight 1 ε (stdSign W)) 1

lemma fill_gauge (ε : W → Bool) (h : ζ x = some 0) :
    standardGauge ε ζ * jwSign (x,(0:Fin 2)) ((emb ζ).erase (x,0)) =
      (colourSign ε x * (-1:ℝ)^(holes ζ).card) *
        (remSign (stdSign W) {x} ζ * standardGauge ε (unfillHoles {x} ζ)) := by
  let s := stdSign W
  have hx : x ∉ holes ζ := by simp [h]
  have hh : pairGauge s s (holes (unfillHoles {x} ζ)) = pairGauge s s (holes ζ) := by
    rw [unfill_one,pairGauge_insert _ _ hx]
    simp [s.sq_one]
  have he := orient_fill s h
  dsimp only at he
  rw [filled_column s h] at he
  unfold standardGauge blockGauge
  rw [← unfill_emb h,hh,unfill_one,Finset.prod_insert hx,colourWeight,one_mul,
    one_mul,one_mul]
  unfold s at he
  linear_combination
    (pairGauge (stdSign W) (stdSign W) (holes ζ) *
      ∏ y ∈ holes ζ, colourWeight 1 ε (stdSign W) y) * he -
    (pairGauge (stdSign W) (stdSign W) (holes ζ) * orient (liftSign (stdSign W))
      (emb (unfillHoles {x} ζ)) * colSign (stdSign W) x * (-1)^(holes ζ).card *
      remSign (stdSign W) {x} ζ * ∏ y ∈ holes ζ, colourWeight 1 ε (stdSign W) y) *
      colourSign_mul_self ε x

end ExactHubbard.Coherent
