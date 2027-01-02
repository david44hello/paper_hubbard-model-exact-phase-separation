-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Sectors
public import HubbardCoexistence.Phys.Gauge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open HubbardCoexistence

open HubbardCoexistence.Phys
open scoped InnerProductSpace

namespace Swap
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def patch (P X Y : Finset ι) : Finset ι := (X ∩ P) ∪ (Y \ P)

omit [Fintype ι] in
theorem patch_mem {P X Y : Finset ι} {x : ι} :
    x ∈ patch P X Y ↔ if x ∈ P then x ∈ X else x ∈ Y := by
  by_cases h : x ∈ P <;> simp [patch,h]

theorem patch_flip (P X Y : Finset ι) : patch Pᶜ X Y = patch P Y X := by
  ext i
  by_cases h : i ∈ P <;> simp [patch_mem,h]

omit [Fintype ι] in
theorem patch_self (P X Y : Finset ι) : patch P (patch P X Y) (patch P Y X) = X := by
  ext i
  by_cases h : i ∈ P <;> simp [patch_mem,h]

def rearrange (P : Finset ι) : Finset ι × Finset ι ≃ Finset ι × Finset ι where
  toFun p := (patch P p.1 p.2,patch P p.2 p.1)
  invFun p := (patch P p.1 p.2,patch P p.2 p.1)
  left_inv := by rintro ⟨X,Y⟩; exact Prod.ext (patch_self P X Y) (patch_self P Y X)
  right_inv := by rintro ⟨X,Y⟩; exact Prod.ext (patch_self P X Y) (patch_self P Y X)

def separate (P : Finset ι) : SignRule ι where
  sgn x y := if x ∈ P then (if y ∈ P then (stdSign ι).sgn x y else -1)
    else (if y ∈ P then 1 else (stdSign ι).sgn x y)
  sq_one x y := by split_ifs <;> simp [(stdSign ι).sq_one]
  anti x y h := by split_ifs <;> simp [(stdSign ι).anti x y h]

def LocalSigns (P : Finset ι) (s : SignRule ι) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ i ∉ P, s.sgn i a * s.sgn i b = 1

theorem inside (P : Finset ι) : LocalSigns P (separate P) := by
  intro a ha b hb i hi
  simp [separate,ha,hb,hi]

theorem outside (P : Finset ι) : LocalSigns Pᶜ (separate P) := by
  intro a ha b hb i hi
  simp only [Finset.mem_compl,not_not] at ha hb hi
  simp [separate,ha,hb,hi]

def Gauge (s : SignRule ι) (g : Finset ι → ℝ) : Prop :=
  (∀ X, g X * g X = 1) ∧ ∀ a b X, b ∈ X → a ∉ X →
    hopAmp s a b X = g (hopTo a b X) * g X * hopAmp (stdSign ι) a b X

lemma gauge_exists (s : SignRule ι) : ∃ g, Gauge s g := by
  obtain ⟨g,hg,h⟩ := hopAmp_gauge (stdSign ι) s
  exact ⟨g,hg,h⟩

omit [Fintype ι] in
lemma amp_restrict {P : Finset ι} {s : SignRule ι} (hs : LocalSigns P s)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ P) (X : Finset ι) :
    hopAmp s b a X = hopAmp s b a (X ∩ P) := by
  unfold hopAmp
  symm
  refine Finset.prod_subset (Finset.erase_subset_erase a Finset.inter_subset_left) ?_
  intro i hi he
  have hm := Finset.mem_erase.mp hi
  exact hs b hb a ha i fun hip => he (Finset.mem_erase.mpr ⟨hm.1,Finset.mem_inter.mpr ⟨hm.2,hip⟩⟩)

omit [Fintype ι] in
lemma amp_patch {P : Finset ι} {s : SignRule ι} (hs : LocalSigns P s)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ P) (X Y : Finset ι) :
    hopAmp s b a X = hopAmp s b a (patch P X Y) := by
  have he : patch P X Y ∩ P = X ∩ P := by
    ext i
    by_cases h : i ∈ P <;> simp [patch_mem,h]
  rw [amp_restrict hs ha hb X,amp_restrict hs ha hb (patch P X Y),he]

omit [Fintype ι] in
lemma move_first {P : Finset ι} {a b : ι} (ha : a ∈ P) (hb : b ∈ P) (X Y : Finset ι) :
    patch P (hopTo b a X) Y = hopTo b a (patch P X Y) := by
  ext i
  by_cases h : i ∈ P
  · simp [patch_mem,hopTo,h]
  · have h1 : i ≠ a := fun e => h (e.symm ▸ ha)
    have h2 : i ≠ b := fun e => h (e.symm ▸ hb)
    simp [patch_mem,hopTo,h,h1,h2]

omit [Fintype ι] in
lemma move_second {P : Finset ι} {a b : ι} (ha : a ∈ P) (hb : b ∈ P) (X Y : Finset ι) :
    patch P Y (hopTo b a X) = patch P Y X := by
  ext i
  by_cases h : i ∈ P
  · simp [patch_mem,h]
  · have h1 : i ≠ a := fun e => h (e.symm ▸ ha)
    have h2 : i ≠ b := fun e => h (e.symm ▸ hb)
    simp [patch_mem,hopTo,h,h1,h2]

/-- Product amplitudes after exchanging two parts of two copies. A change
of fermion order is performed on each input and on the output. -/
def splice (P : Finset ι) (g : Finset ι → ℝ) (ψ φ : Fock ι) (Y : Finset ι) : Fock ι :=
  WithLp.toLp 2 fun X => (g X : ℂ) *
    ((g (patch P X Y) : ℂ) * ψ (patch P X Y)) *
    ((g (patch P Y X) : ℂ) * φ (patch P Y X))

lemma flip (P : Finset ι) (g : Finset ι → ℝ) (ψ φ : Fock ι) (Y : Finset ι) :
    splice Pᶜ g φ ψ Y = splice P g ψ φ Y := by
  ext X
  simp [splice,patch_flip]
  ring

def Natural (P : Finset ι) (g : Finset ι → ℝ) (A : Module.End ℂ (Fock ι)) : Prop :=
  ∀ ψ φ Y, A (splice P g ψ φ Y) = splice P g (A ψ) φ Y

theorem bilinear {P : Finset ι} {s : SignRule ι} {g : Finset ι → ℝ}
    (hs : LocalSigns P s) (hg : Gauge s g) {a b : ι} (ha : a ∈ P) (hb : b ∈ P) :
    Natural P g (create a * annihilate b) := by
  intro ψ φ Y
  ext X
  by_cases hab : a = b
  · subst b
    rw [create_annihilate_self_apply]
    simp only [splice,WithLp.ofLp_toLp,create_annihilate_self_apply,patch_mem,ha,ite_true]
    split <;> simp
  rw [create_annihilate_apply hab]
  simp only [splice,WithLp.ofLp_toLp,create_annihilate_apply hab,patch_mem,ha,hb,ite_true]
  by_cases h : a ∈ X ∧ b ∉ X
  · rw [ite_eq_left h,ite_eq_left h,move_first ha hb,move_second ha hb]
    have h0 := amp_patch hs ha hb X Y
    rw [hg.2 b a X h.1 h.2, hg.2 b a (patch P X Y)
      (by simpa [patch_mem,ha] using h.1) (by simpa [patch_mem,hb] using h.2)] at h0
    have h1 := congrArg (fun z => z*g X*g (hopTo b a (patch P X Y))) h0
    have h2 (Z : Finset ι) := hg.1 Z
    have he : hopAmp (stdSign ι) b a X * g (hopTo b a X) * g (hopTo b a (patch P X Y)) =
        g X * g (patch P X Y) * hopAmp (stdSign ι) b a (patch P X Y) := by

      linear_combination h1 -
        (g (hopTo b a X) * hopAmp (stdSign ι) b a X * g (hopTo b a (patch P X Y))) * h2 X +
        (g (patch P X Y) * hopAmp (stdSign ι) b a (patch P X Y) * g X) * h2 (hopTo b a (patch P X Y))
    have he' := congrArg (fun z : ℝ => (z : ℂ)) he
    push_cast at he'
    linear_combination (ψ (hopTo b a (patch P X Y)) * g (patch P Y X) * φ (patch P Y X)) * he'
  · simp [h]
end Swap

end FixedU
