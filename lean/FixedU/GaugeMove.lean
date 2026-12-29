-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JointRead
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L]
  {g : TJConf (V d L) → ℝ} {u : Occupation d L → ℝ} {t : V d L} {ψ : Vec d L}


def moveCfg (t : V d L) : TJConf (V d L) ≃ TJConf (V d L) where
  toFun η x := η (x - t)
  invFun η x := η (t + x)
  left_inv η := by ext x; simp [add_sub_cancel_left]
  right_inv η := by ext x; simp

omit [NeZero L] in
lemma move_apply (η : TJConf (V d L)) (x : V d L) : moveCfg (d := d) t η (t+x) = η x := by
  change η (t+x-t) = _
  rw [add_sub_cancel_left]

omit [NeZero L] in
lemma move_swap (x y : V d L) (η : TJConf (V d L)) :
    moveCfg (d := d) t (swapAt x y η) = swapAt (t+x) (t+y) (moveCfg (d := d) t η) := by
  funext z
  obtain ⟨w,rfl⟩ := (Equiv.addLeft t).surjective z
  rw [add_left_app (d := d),move_apply]
  by_cases hx : w = x
  · rw [hx,swapAt_left,swapAt_left,move_apply]
  by_cases hy : w = y
  · rw [hy,swapAt_right,swapAt_right,move_apply]
  rw [swapAt_of_ne hx hy, swapAt_of_ne (by simpa using hx) (by simpa using hy),move_apply]

lemma move_emb (η : TJConf (V d L)) :
    (emb η).map (shiftO (d := d) t).toEmbedding = emb (moveCfg (d := d) t η) := by
  ext ⟨z,i⟩
  obtain ⟨w,rfl⟩ := (Equiv.addLeft t).surjective z
  change (shiftO (d := d) t (w,i) ∈ _) ↔ _
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_emb,add_left_app (d := d),move_apply]

def coeff (g : TJConf (V d L) → ℝ) (t : V d L) (u : Occupation d L → ℝ)
    (η : TJConf (V d L)) : ℝ := g η * u (emb η) * g (moveCfg (d := d) t η)

lemma coeff_sq (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) (η : TJConf (V d L)) :
    coeff (d := d) g t u η * coeff (d := d) g t u η = 1 := by
  unfold coeff
  rw [mul_mul_mul_comm,mul_mul_mul_comm (g η),hg.sq_one,hg.sq_one,hu.1,one_mul,one_mul]

lemma coeff_norm (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) (η : TJConf (V d L)) :
    ‖(coeff (d := d) g t u η : ℂ)‖ = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,pow_two,coeff_sq hg hu,one_pow]

lemma move_gauged (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (u : Occupation d L → ℝ) (ψ : Vec d L) (η : TJConf (V d L)) :
    LocalGauge.gauged g (pull (shiftO (d := d) t) u ψ) η =
    (coeff (d := d) g t u η : ℂ) * LocalGauge.gauged g ψ (moveCfg (d := d) t η) := by
  unfold LocalGauge.gauged coeff
  rw [pull_apply,move_emb]
  push_cast
  have h1 : (g (moveCfg (d := d) t η) : ℂ) * g (moveCfg (d := d) t η) = 1 := by
    rw [← Complex.ofReal_mul,hg.sq_one,Complex.ofReal_one]
  linear_combination -(g η * u (emb η) * ψ (emb (moveCfg (d := d) t η))) * h1

lemma move_sign (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y)
    {η : TJConf (V d L)} {i : Fin 2} (hx : η x = none) (hy : η y = some i) :
    holeSign (stdSign _) x y η * coeff (d := d) g t u η =
    coeff (d := d) g t u (swapAt x y η) *
      holeSign (stdSign _) (t+x) (t+y) (moveCfg (d := d) t η) := by
  have ha' : (torusGraph d.toNat L).Adj (t+x) (t+y) := by
    simpa [torusGraph,add_assoc] using ha
  have hm := hopAmp_map (shiftO (d := d) t) (stdSign _) (x,i) (y,i) (emb η)
  rw [move_emb,hu.2 _ _ _ ((mem_emb η y i).mpr hy) (by simp [hx]),
    hg.hop x y η i ha hx hy,← emb_swapAt_hop hx hy] at hm
  have hh := hg.hop (t+x) (t+y) (moveCfg (d := d) t η) i ha'
    ((move_apply η x).trans hx) ((move_apply η y).trans hy)
  rw [← move_swap] at hh
  have h := hh.symm.trans hm
  apply mul_left_cancel₀ (show coeff (d := d) g t u (swapAt x y η) ≠ 0 from
    fun he => by have := coeff_sq hg hu (swapAt x y η); simp [he] at this)
  rw [← mul_assoc (coeff (d := d) g t u (swapAt x y η)) (coeff (d := d) g t u (swapAt x y η)),
    coeff_sq hg hu,one_mul]
  let a := g (moveCfg (d := d) t (swapAt x y η))
  let b := g (moveCfg (d := d) t η)
  have he : (a*b)*(a*b) = 1 := by unfold a b; rw [mul_mul_mul_comm,hg.sq_one,hg.sq_one,one_mul]
  unfold coeff
  linear_combination -(a*b) * h + (holeSign (stdSign _) (t+x) (t+y) (moveCfg (d := d) t η)) * he

theorem translate_ordCost (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) (_hp : ψ ∈ projectedSpace (V d L))
    {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y) :
    ordCost (stdSign _) x y (LocalGauge.gauged g (pull (shiftO (d := d) t) u ψ)) =
    ordCost (stdSign _) (t+x) (t+y) (LocalGauge.gauged g ψ) := by
  unfold ordCost
  refine Eq.trans ?_ (Equiv.sum_comp (moveCfg (d := d) t) _)
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [move_apply]
  by_cases hx : η x = none
  · rw [ite_eq_left hx,ite_eq_left hx]
    cases hy : η y with
    | none => simp only [ite_true,move_gauged hg,norm_mul,coeff_norm hg hu,one_mul]
    | some i =>
      have hs := congrArg Complex.ofReal (move_sign hg hu ha hx hy)
      push_cast at hs
      simp only [reduceCtorEq,ite_false,move_gauged hg,move_swap,Complex.real_smul]
      rw [← mul_assoc,hs,mul_assoc,← mul_sub,norm_mul,coeff_norm hg hu,one_mul]
  · simp [hx]

theorem translate_vacancy (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) (_hp : ψ ∈ projectedSpace (V d L))
    (x : V d L) :
    occupation d {x} (LocalGauge.gauged g (pull (shiftO (d := d) t) u ψ)) =
    occupation d {t+x} (LocalGauge.gauged g ψ) := by
  unfold occupation
  refine Eq.trans ?_ (Equiv.sum_comp (moveCfg (d := d) t) _)
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [move_gauged hg,norm_mul,coeff_norm hg hu,one_mul]
  rw [Finset.inter_comm, Finset.inter_comm (holes (moveCfg (d := d) t η))]
  by_cases hx : η x = none <;> simp [move_apply,hx]

end Spin

end FixedU
