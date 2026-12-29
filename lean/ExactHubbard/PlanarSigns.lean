-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarKernel
public import ExactHubbard.ShiftPhase
public import FixedU.PlanarCov
import all ExactHubbard.ShiftPhase
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface


open Filter Topology HubbardCoexistence HubbardFerro WeakExchange
open HubbardCoexistence.Phys HubbardSurface SquareTJ.Statements2D
namespace PlanarCost

variable {L n : ℕ} [NeZero L]
  {g : TJConf (V .d2 L) → ℝ} {t : V .d2 L} {u : Occupation .d2 L → ℝ}

def shiftFactor (t : V .d2 L) (η : TJConf (V .d2 L)) := translateGauge t (holes η)

lemma shiftFactor_sq (t : V .d2 L) (η : TJConf (V .d2 L)) : shiftFactor t η ^ 2 = 1 := by
  rw [sq]
  exact translateGauge_sq _ _

lemma move_eq_translate (η : TJConf (V .d2 L)) :
    Spin.moveCfg (d := .d2) t η = translateConf t η := by
  funext z
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective z
  rw [Spin.add_left_app (d := .d2), Spin.move_apply]
  simp only [translateConf,add_sub_cancel_left]

private lemma planar_coeff_hop (hg : IsLocalGauge (torusGraph Dim.d2.toNat L) g)
    (hu : Spin.shiftSigns (d := .d2) t u)
    {x y : V .d2 L} (ha : (torusGraph Dim.d2.toNat L).Adj x y)
    {η : TJConf (V .d2 L)} {i : Fin 2} (hx : η x = none) (hy : η y = some i) :
    Spin.coeff (d := .d2) g t u (swapAt x y η) *
        shiftFactor t (swapAt x y η) =
      Spin.coeff (d := .d2) g t u η * shiftFactor t η := by
  have he : holeSign (stdSign _) (t+x) (t+y) (Spin.moveCfg (d := .d2) t η) =
      shiftFactor t (swapAt x y η) * shiftFactor t η *
        holeSign (stdSign _) x y η := by
    rw [move_eq_translate,add_comm t x,add_comm t y]
    refine (holeSign_translateConf t x y η).trans ?_
    exact JointState.pairGauge_holeSign (stdSign _) (shiftSignRule t) hx (by simp [hy])
  have hn : holeSign (stdSign (V .d2 L)) x y η ≠ 0 := by
    rw [holeSign_eq_hopAmp]
    intro hz
    have hs := hopAmp_mul_self (stdSign (V .d2 L)) y x (holes η)
    simp [hz] at hs
  have h := Spin.move_sign (d := .d2) hg hu ha hx hy
  rw [he,mul_comm (holeSign (stdSign _) x y η),← mul_assoc,← mul_assoc] at h
  have h' := mul_right_cancel₀ hn h
  change Spin.coeff (d := .d2) g t u (swapAt x y η) * shiftFactor t (swapAt x y η) =
    Spin.coeff (d := .d2) g t u η * shiftFactor t η
  rw [h',mul_assoc _ (shiftFactor t η),← sq,shiftFactor_sq,mul_one]

/-- At fixed vacancy count, the physical translation coefficient agrees
with the gauge of the planar translation up to one constant sign. -/
theorem planar_sign (hL : IsEvenTorusSize L) (h : ℕ)
    (hg : IsLocalGauge (torusGraph Dim.d2.toNat L) g)
    (hu : Spin.shiftSigns (d := .d2) t u) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ η : TJConf (V .d2 L), (holes η).card = h →
      Spin.coeff (d := .d2) g t u η = c * shiftFactor t η := by
  let F := fun η : TJConf (V .d2 L) =>
    Spin.coeff (d := .d2) g t u η * shiftFactor t η
  have hs (η : TJConf (V .d2 L)) : F η * F η = 1 := by
    unfold F
    rw [mul_mul_mul_comm,Spin.coeff_sq (d := .d2) hg hu,one_mul,← sq,shiftFactor_sq]
  have hf : IsLocalGauge (torusGraph Dim.d2.toNat L) (fun η => g η * F η) := by
    refine stable_gauge hg hs ?_ ?_
    · intro x y η i ha hx hy
      exact planar_coeff_hop hg hu ha hx hy
    · intro x η i j hx hji
      have hn : η x ≠ none := by simp [hx]
      have he : shiftFactor t (Function.update η x (some i)) =
          shiftFactor t η :=
        congrArg (translateGauge t) (LocalGauge.holes_update i hn)
      unfold F
      rw [stable_coeff_spin (d := .d2) hg hu hx hji,he]
  by_cases hex : ∃ ξ : TJConf (V .d2 L), (holes ξ).card = h
  · obtain ⟨ξ,hξ⟩ := hex
    refine ⟨F ξ,by rw [sq,hs],?_⟩
    intro η hη
    have hc := torus_reachable (d := .d2) (L := L) (by
      have := hL.1
      omega)
    have he := Coherent.equal_count hc hg hf ξ η (hη.trans hξ.symm)
    change g η * (g η * F η) = g ξ * (g ξ * F ξ) at he
    rw [← mul_assoc,hg.sq_one η,one_mul,← mul_assoc,hg.sq_one ξ,one_mul] at he
    change Spin.coeff (d := .d2) g t u η = F ξ * shiftFactor t η
    rw [← he]
    unfold F
    rw [mul_assoc,← sq,shiftFactor_sq,mul_one]
  · exact ⟨1,one_pow _,fun η hη => (hex ⟨η,hη⟩).elim⟩


open SquareTJ.PlanarZ
def Moves (t : V .d2 L) (f g : Family (Fin n) L) :=
  ∀ i, ∃ a : ℝ, a*a = 1 ∧
    (fun x => g x i) = fun x => (a:ℂ) * translateWaveC t (fun y => f y i) x

lemma moves_of_numbered (ht : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph 2 L) g)
    (hu : Spin.shiftSigns (d := .d2) t u) (r : Recorded .d2 L n)
    (hr : JointState.SectorMixture (projectedFamily r g)) :
    Moves t (projectedFamily r g) (projectedFamily (movedRecord r hu) g) := by
  intro i
  obtain ⟨k,hk⟩ := hr i
  obtain ⟨a,ha,he⟩ := planar_sign ht k hg (t := t) hu
  refine ⟨a,by rwa [← sq],?_⟩
  funext x
  change LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := .d2) t) u (r.ψ i)) x = _
  rw [Spin.move_gauged (d := .d2) hg,move_eq_translate]
  unfold translateWaveC
  by_cases h : (holes x).card = k
  · rw [he x h,Complex.ofReal_mul,mul_assoc]
    rfl
  have hc : (holes (translateConf t x)).card ≠ k := by
    rw [holes_translateConf,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact h
  change _ * projectedFamily r g (translateConf t x) i = _
  simp only [hk _ hc,mul_zero]

lemma Moves.difference {f g g' : Family (Fin n) L} {a Q : V .d2 L}
    (h : Moves a f g) (h' : Moves (a+Q) f g') : Moves Q g g' := by
  intro i
  obtain ⟨c,hc,hg⟩ := h i
  obtain ⟨d,hd,hg'⟩ := h' i
  obtain ⟨s,hs,he⟩ := translateWaveC_add_eq_smul a Q (fun x => f x i)
  refine ⟨d*s*c,by rw [mul_mul_mul_comm,mul_mul_mul_comm d,hd,hs,hc]; norm_num,?_⟩
  rw [hg',hg,he]
  funext x
  simp only [translateWaveC,Complex.ofReal_mul]
  have hc' := congrArg Complex.ofReal hc
  push_cast at hc'
  linear_combination - (d:ℂ) * (s:ℂ) * (translateGauge Q (holes x):ℂ) *
    (translateGauge a (holes (translateConf Q x)):ℂ) *
    (f (translateConf a (translateConf Q x)) i) * hc'

end PlanarCost

end ExactHubbard.Coherent
