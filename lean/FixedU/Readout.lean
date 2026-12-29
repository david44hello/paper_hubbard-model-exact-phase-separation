-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Stable
public import FixedU.Locality
public import WeakExchange.ChainLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {L q k M h : ℕ} [NeZero L] {J b : ℝ}

def readingOf (D : Grid d L q) (J b : ℝ) (M k : ℕ) : Reading d L q :=
  let E := D.entries J b M k
  ⟨D,E.length,fun i => (E.get i).1,fun i => (E.get i).2.1.u,D.entries_partition J b M k⟩

theorem reading_legal (D : Grid d L q) (hb : 0 < b) (J : ℝ) (M k : ℕ) :
    (readingOf D J b M k).legal J b M := by
  intro i
  let E := D.entries J b M k
  obtain ⟨_,hcl,_,_,hfits⟩ := D.planTree_invariant (J := J) hb M k (E.get i) (List.get_mem E i)
  exact ⟨fun X hX => (hfits X hX).1,hcl.2.2⟩

theorem holes_number {φ : Vec d L} (hp : φ ∈ sectorP d L h)
    {X : Occupation d L} (hx : φ X ≠ 0) (hh : h ≤ torusSites d L) :
    (vacant (d := d) X).card = h := by
  have hn : NoDouble X := by by_contra ht; exact hx (hp.1 X ht)
  have hc : X.card = torusSites d L - h := by by_contra ht; exact hx (hp.2 X ht)
  have he := keys_equal (d := d) Finset.univ X hn
  have hl : Fintype.card (V d L) - X.card = (vacant (d := d) X).card :=
    congrArg (fun z : Key d L => z.2.val) he
  have ht : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  omega

/-- The fraction of non-full volume follows from the actual adaptive
read plan of the projected model. No energy information enters the count. -/
theorem reading_low (D : Grid d L q) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b < 1/8) (M : ℕ) :
    LowCount d J (8*b) (levelGap b k) (readingOf D J b M k) := by
  intro h hh hρ ψ hp hu
  let r := readingOf D J b M k
  let E := D.entries J b M k
  let C := 8*b/2 * levelGap b k * torusSites d L
  have hmass : ∑ i, ‖r.leaf ψ i‖^2 = 1 := by rw [r.sum_mass,hu,one_pow]
  change C ≤ r.nonfull ψ
  unfold Reading.nonfull
  calc
    C = ∑ i, C * ‖r.leaf ψ i‖^2 := by rw [← Finset.mul_sum,hmass,mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h0 : r.leaf ψ i = 0
      · simp [h0]
      obtain ⟨X,hX⟩ : ∃ X, r.leaf ψ i X ≠ 0 := by
        by_contra! he
        exact h0 (by ext X; exact he X)
      have hh' := holes_number (mask_sector hp (r.amplitudes i)) hX hh
      have hnon : (E.get i).1 (vacant (d := d) X) ≠ 0 := by
        have hne : r.amplitudes i (vacant (d := d) X) ≠ 0 :=
          fun hzero => hX (by simp [Reading.leaf,maskHoles,hzero])
        exact hne
      obtain ⟨_,hcl,_,_,hfit⟩ := D.planTree_invariant (J := J) hb M k (E.get i) (List.get_mem E i)
      have hl := D.top_nonfull_volume (M := M) (st := (E.get i).2.1) hJ (by positivity : 0 < 8*b)
        (by linarith) hk hρ hh'
      rw [show 8*b/8=b by ring] at hl
      exact mul_le_mul_of_nonneg_right (hl hcl (hfit _ hnon)) (sq_nonneg _)

def PlanFloor (Z : Perturbation d) (J b m p c : ℝ) (q M : ℕ) : Prop :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (hL : q ∣ L) (h₂ : 2*q ≤ L), blockSide q k ∣ L →
      FloorAt Z J m p c η (readingOf (symGrid d L q hL h₂) J b M k)

def PlanCharge (Z : Perturbation d) (J b m c : ℝ) (q M : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (hL : q ∣ L) (h₂ : 2*q ≤ L), blockSide q k ∣ L →
      ChainAt Z J m c (a k) (readingOf (symGrid d L q hL h₂) J b M k)

theorem contours_of_plan {Z : Perturbation d} {m p c : ℝ} {a : ℕ → ℝ}
    (hJ : 0 < J) (hb : 0 < b) (hb' : b < 1/8) (hq : 0 < q) (hc : 0 < c)
    (ha : Tendsto (fun k => a k / levelGap b k) atTop (𝓝 0))
    (hch : PlanCharge Z J b m c q M a) (hfloor : PlanFloor Z J b m p c q M) :
    Contours Z J (8*b) m p := by
  refine ⟨q,M,c,a,levelGap b,hq,hc,levelGap_pos hb,ha,?_⟩
  intro k η hη
  filter_upwards [hch k,hfloor k η hη,eventually_ge_atTop (2*q)] with L h1 h2 hL
  intro inst ht hk
  have hd : q ∣ L := (dvd_blockSide q k).trans hk
  let D := symGrid d L q hd hL
  refine ⟨readingOf D J b M k,?_,reading_low D hk hJ hb hb' M,h1 ht hd hL hk,h2 ht hd hL hk⟩
  rw [show 8*b/8=b by ring]
  exact reading_legal D hb J M k

end FixedU
