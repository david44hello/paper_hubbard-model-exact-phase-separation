-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The local gauge proof adapts Phys.exists_localGauge and the regional ordering in
-- FixedU.OrderedGauge. The adapted proof retains the Apache-2.0 license.
module

public import ExactHubbard.Orient
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState

variable {W : Type} [Fintype W] [DecidableEq W]

def blockGauge (s' : SignRule W) (w : W → ℝ) (c : ℝ) (η : TJConf W) :=
  pairGauge (stdSign W) s' (holes η) *
    ((c * orient (liftSign s') (emb η)) * ∏ x ∈ holes η, w x)

open LocalGauge in
theorem block_gauge {G : SimpleGraph W} (s' : SignRule W) {w : W → ℝ}
    (hw : ∀ x, w x * w x = 1)
    (hwedge : ∀ x y, G.Adj x y → w y * w x = -(colSign s' y * colSign s' x))
    {c : ℝ} (hc : c*c = 1) : IsLocalGauge G (blockGauge s' w c) := by
  unfold blockGauge
  let s := stdSign (W × Fin 2)
  let gF := fun X => c * orient (liftSign s') X
  have hgF : ∀ X, gF X * gF X = 1 := fun X => by
    dsimp only [gF]
    rw [mul_mul_mul_comm,hc,orient_sq,mul_one]
  have hhop (a b : W × Fin 2) (X : Finset (W × Fin 2)) (hb : b ∈ X) (ha : a ∉ X) :
      hopAmp s a b X = gF (hopTo a b X) * gF X * hopAmp (liftSign s') a b X := by
    dsimp only [gF,orient]
    rw [mul_mul_mul_comm c,hc,one_mul,mul_mul_mul_comm,pairGauge_sq,one_mul]
    exact pairGauge_hopAmp _ _ hb ha
  let gV : Finset W → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨⟨fun η => ?_, ?_, ?_⟩, ?_⟩
  · rw [mul_mul_mul_comm,pairGauge_sq,one_mul]
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [hx]
    have hyS : (y, σ) ∈ emb η := by simp [hy]
    have hxh : x ∈ holes η := by simp [hx]
    have hyh : y ∉ holes η := by simp [hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      rw [h1,hwedge x y hadj]
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2
    rw [mul_mul_mul_comm (pairGauge _ _ _),mul_comm (pairGauge _ _ _ * _),mul_assoc,
      ← pairGauge_holeSign (stdSign W) s' hx (by simp [hy])]
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    have he : pairGauge (stdSign W) s' (holes (swapAt x y η)) =
        pairGauge (stdSign W) s' (holes η) := congrArg (pairGauge (stdSign W) s')
          (holes_swapAt_exchange (by simp [hx]) (by simp [hy]))
    rw [mul_mul_mul_comm (pairGauge _ _ _),he,pairGauge_sq,one_mul]
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  · intro x η σ τ hx hτσ
    have hxS : (x, τ) ∈ emb η := by simp [hx]
    have hxS' : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have he : pairGauge (stdSign W) s' (holes (Function.update η x (some σ))) =
        pairGauge (stdSign W) s' (holes η) := congrArg (pairGauge (stdSign W) s')
          (holes_update σ (by simp [hx]))
    rw [mul_mul_mul_comm (pairGauge _ _ _),he,pairGauge_sq,one_mul]
    change _ = gF (emb (Function.update η x (some σ))) * gV (holes (Function.update η x (some σ))) *
      (gF (emb η) * gV (holes η))
    rw [hhop _ _ _ hxS hxS', hopAmp_liftSign_spin s' σ hx, emb_update σ hx,
      holes_update σ (by simp [hx])]
    linear_combination (-(gF (hopTo (x, σ) (x, τ) (emb η)) * gF (emb η))) * hgV (holes η)



def colourWeight (t : ℝ) (ε : W → Bool) (s : SignRule W) (z : W) :=
  t * (colSign s z * colourSign ε z)

lemma colour_sq {t : ℝ} (ht : t*t = 1) (ε : W → Bool) (s : SignRule W) (z : W) :
    colourWeight t ε s z * colourWeight t ε s z = 1 := by
  rw [colourWeight,mul_mul_mul_comm,ht,mul_mul_mul_comm,colSign_mul_self,colourSign_mul_self]
  simp

theorem colour_gauge {G : SimpleGraph W} (s : SignRule W) {ε : W → Bool}
    (hε : ∀ x y, G.Adj x y → ε x ≠ ε y) {t c : ℝ} (ht : t*t = 1) (hc : c*c = 1) :
    IsLocalGauge G (blockGauge s (colourWeight t ε s) c) := by
  refine block_gauge s (colour_sq ht ε s) ?_ hc
  intro x y h
  rw [colourWeight,colourWeight,mul_mul_mul_comm,ht,one_mul,mul_mul_mul_comm,
    colourSign_mul_of_ne (hε y x h.symm)]
  ring

end ExactHubbard.Coherent
