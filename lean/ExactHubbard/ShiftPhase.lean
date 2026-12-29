-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GaugeSectors
public import FixedU.GaugeMove
public import WeakExchange.GlueAverageShift
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

/-- A sign invariant under vacancy moves and on-site spin changes
can be absorbed into a local gauge. -/
private lemma stable_gauge {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {g F : TJConf W → ℝ}
    (hg : IsLocalGauge G g) (hsq : ∀ η, F η * F η = 1)
    (hhop : ∀ (x y : W) (η : TJConf W) (i : Fin 2),
      G.Adj x y → η x = none → η y = some i → F (swapAt x y η) = F η)
    (hspin : ∀ (x : W) (η : TJConf W) (i j : Fin 2),
      η x = some j → j ≠ i → F (Function.update η x (some i)) = F η) :
    IsLocalGauge G (fun η => g η * F η) := by
  have hp (θ η : TJConf W) (he : F θ = F η) :
      g θ * F θ * (g η * F η) = g θ * g η := by
    rw [mul_mul_mul_comm,he,hsq,mul_one]
  refine ⟨⟨fun η => (hp η η rfl).trans (hg.sq_one η),?_,?_⟩,?_⟩
  · intro x y η i ha hx hy
    rw [hg.hop x y η i ha hx hy,← hp _ _ (hhop x y η i ha hx hy)]
  · intro x y η i j ha hx hy hji
    have hxy : x ≠ y := G.ne_of_adj ha
    have he : swapAt x y η =
        Function.update (Function.update η x (some i)) y (some j) := by
      funext z
      by_cases hzx : z = x
      · rw [hzx,swapAt_left,hy,Function.update_of_ne hxy,Function.update_self]
      by_cases hzy : z = y
      · rw [hzy,swapAt_right,hx,Function.update_self]
      rw [swapAt_of_ne hzx hzy,Function.update_of_ne hzy,Function.update_of_ne hzx]
    have hy' : Function.update η x (some i) y = some i := by
      rw [Function.update_of_ne hxy.symm,hy]
    have hs : F (swapAt x y η) = F η := by
      rw [he,hspin y _ j i hy' hji.symm,hspin x η i j hx hji]
    rw [hg.exchange x y η i j ha hx hy hji,← hp _ _ hs]
  · intro x η i j hx hji
    rw [hg.spin x η i j hx hji,← hp _ _ (hspin x η i j hx hji)]

variable {d : Dim} {L : ℕ} [NeZero L]
  {g : TJConf (V d L) → ℝ} {t : V d L} {u : Occupation d L → ℝ}

omit [NeZero L] in
private lemma stable_move_update (η : TJConf (V d L)) (x : V d L) (i : Fin 2) :
    Spin.moveCfg (d := d) t (Function.update η x (some i)) =
      Function.update (Spin.moveCfg (d := d) t η) (t+x) (some i) := by
  funext z
  obtain ⟨w,rfl⟩ := (Equiv.addLeft t).surjective z
  rw [Spin.add_left_app (d := d),Spin.move_apply]
  by_cases h : w = x
  · rw [h,Function.update_self,Function.update_self]
  have h' : t+w ≠ t+x := by simpa using h
  rw [Function.update_of_ne h,Function.update_of_ne h',Spin.move_apply]

/-- The full electron relabelling sign cancels the change of the
two local gauges under an on-site spin flip. -/
private lemma stable_coeff_spin (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u) {x : V d L}
    {η : TJConf (V d L)} {i j : Fin 2} (hx : η x = some j) (hji : j ≠ i) :
    Spin.coeff (d := d) g t u (Function.update η x (some i)) =
      Spin.coeff (d := d) g t u η := by
  have hn : (x,i) ∉ emb η := by simpa [mem_emb,hx] using hji
  have hm := hopAmp_map (Spin.shiftO (d := d) t) (stdSign _) (x,i) (x,j) (emb η)
  rw [Spin.move_emb,hu.2 _ _ _ ((mem_emb η x j).mpr hx) hn,
    hg.spin x η i j hx hji,← LocalGauge.emb_update i hx] at hm
  have hh := hg.spin (t+x) (Spin.moveCfg (d := d) t η) i j
    ((Spin.move_apply (d := d) (t := t) η x).trans hx) hji
  rw [← stable_move_update (d := d) (t := t) η x i] at hh
  let θ := Function.update η x (some i)
  have hp : g (Spin.moveCfg (d := d) t θ) * g (Spin.moveCfg (d := d) t η) =
      g θ * u (emb θ) * (g η * u (emb η)) := by
    calc
      _ = u (emb θ) * u (emb η) * (g θ * g η) := hh.symm.trans hm
      _ = _ := by rw [mul_comm,mul_mul_mul_comm]
  have hb : g θ * u (emb θ) * (g θ * u (emb θ)) = 1 := by
    rw [mul_mul_mul_comm,hg.sq_one,hu.1,one_mul]
  have he := ratio_agree
    (hg.sq_one (Spin.moveCfg (d := d) t η)) hb hp
  unfold Spin.coeff
  exact (mul_comm _ _).trans (he.trans (mul_comm _ _))

/-- The physical coefficient and the vacancy relabelling sign
have the same change across an allowed hop. -/
private lemma stable_coeff_hop (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u)
    {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y)
    {η : TJConf (V d L)} {i : Fin 2} (hx : η x = none) (hy : η y = some i) :
    Spin.coeff (d := d) g t u (swapAt x y η) *
        GlueAverage.sign (Equiv.addLeft t) (swapAt x y η) =
      Spin.coeff (d := d) g t u η * GlueAverage.sign (Equiv.addLeft t) η := by
  let e := Equiv.addLeft t
  have hm : Spin.moveCfg (d := d) t η = TorusBox.pushConf e η := by
    funext z
    obtain ⟨w,rfl⟩ := e.surjective z
    exact (Spin.move_apply (d := d) (t := t) η w).trans
      (TorusBox.pushConf_apply e η w).symm
  have he : holeSign (stdSign _) (t+x) (t+y) (Spin.moveCfg (d := d) t η) =
      GlueAverage.sign e (swapAt x y η) * GlueAverage.sign e η *
        holeSign (stdSign _) x y η := by
    rw [hm]
    exact (TorusBox.holeSign_pushConf e (stdSign _) x y η).trans
      ((holeSign_gauge (stdSign _) (comapSign e (stdSign _))).choose_spec.2.2
        x y η hx (by simp [hy]))
  have hn : holeSign (stdSign (V d L)) x y η ≠ 0 := by
    rw [holeSign_eq_hopAmp]
    intro hz
    have hs := hopAmp_mul_self (stdSign (V d L)) y x (holes η)
    simp [hz] at hs
  have h := Spin.move_sign hg hu ha hx hy
  rw [he,mul_comm (holeSign (stdSign _) x y η),← mul_assoc,← mul_assoc] at h
  have h' := mul_right_cancel₀ hn h
  change Spin.coeff (d := d) g t u (swapAt x y η) * GlueAverage.sign e (swapAt x y η) =
    Spin.coeff (d := d) g t u η * GlueAverage.sign e η
  rw [h',mul_assoc _ (GlueAverage.sign e η),← sq,GlueAverage.sign_sq,mul_one]

/-- At fixed vacancy count, the physical translation coefficient agrees
with the vacancy gauge of `GlueAverage.shift` up to one constant sign. -/
theorem stable_sign (hL : IsEvenTorusSize L) (h : ℕ)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ η : TJConf (V d L), (holes η).card = h →
      Spin.coeff (d := d) g t u η = c * GlueAverage.sign (Equiv.addLeft t) η := by
  let e := Equiv.addLeft t
  let F := fun η : TJConf (V d L) =>
    Spin.coeff (d := d) g t u η * GlueAverage.sign e η
  have hs (η : TJConf (V d L)) : F η * F η = 1 := by
    unfold F
    rw [mul_mul_mul_comm,Spin.coeff_sq hg hu,one_mul,← sq,GlueAverage.sign_sq]
  have hf : IsLocalGauge (torusGraph d.toNat L) (fun η => g η * F η) := by
    refine stable_gauge hg hs ?_ ?_
    · intro x y η i ha hx hy
      exact stable_coeff_hop hg hu ha hx hy
    · intro x η i j hx hji
      have hn : η x ≠ none := by simp [hx]
      have he : GlueAverage.sign e (Function.update η x (some i)) =
          GlueAverage.sign e η :=
        (holeSign_gauge (stdSign _) (comapSign e (stdSign _))).choose_spec.2.1 _ _
          (LocalGauge.holes_update i hn)
      unfold F
      rw [stable_coeff_spin hg hu hx hji,he]
  by_cases hex : ∃ ξ : TJConf (V d L), (holes ξ).card = h
  · obtain ⟨ξ,hξ⟩ := hex
    refine ⟨F ξ,by rw [sq,hs],?_⟩
    intro η hη
    have hc := torus_reachable (d := d) (L := L) (by
      have := hL.1
      omega)
    have he := equal_count hc hg hf ξ η (hη.trans hξ.symm)
    change g η * (g η * F η) = g ξ * (g ξ * F ξ) at he
    rw [← mul_assoc,hg.sq_one,one_mul,← mul_assoc,hg.sq_one,one_mul] at he
    change Spin.coeff (d := d) g t u η = F ξ * GlueAverage.sign e η
    rw [← he]
    unfold F
    rw [mul_assoc,← sq,GlueAverage.sign_sq,mul_one]
  · exact ⟨1,one_pow _,fun η hη => (hex ⟨η,hη⟩).elim⟩

end ExactHubbard.Coherent
