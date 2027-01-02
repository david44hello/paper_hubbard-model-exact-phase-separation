-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.OneCube
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {Z : Interaction d} {U b c C C₀ ε S : ℝ} {i : ℕ} {a : V d L}

def spinPrice (d : Dim) (C C₀ : ℝ) :=
  128 * motion d ^ 2 * nodeConst d C C₀ * (4:ℝ)^d.toNat

def totalPrice (d : Dim) (C C₀ : ℝ) :=
  (1/2:ℝ) * hopConst d + 2 * spinPrice d C C₀

lemma total_pos (d : Dim) (hC : tailCost C) (hc : 0 < C₀) :
    0 < totalPrice d C C₀ := by
  have := nodeConst_pos d hC hc
  have := motion_pos d
  have := hopConst_nn d
  unfold totalPrice spinPrice
  positivity

lemma large_charge_bound (hC : tailCost C) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (ht : G.scale U 0 ≤ S+1)
    (hr : rateOK d U S) (hc₀ : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hA : Z.BoundsAt U C₀ ε L) (hcan : G.Canonical) (hq : 2*G.q ≤ L)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12)) (low : Bool) (X : Occupation d L) :
    oscSum Z (G.testAngle U b c i a low) X ≤ spinPrice d C C₀ * G.basePrice U b c i a low X := by
  apply (G.oscillations hC hu hb hc h₁ ht hr hc₀ hε hA hcan hq hi ha hK low X).trans
  have hv := (G.support_budget hu hr.1 hi ha).trans
    (mul_le_mul_of_nonneg_left (G.weightVolume_ge U i a X) (by positivity))
  have hn := nodeConst_pos d hC hc₀
  rw [mul_assoc (nodeConst _ _ _)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hn.le)
    (G.coeff_nn U b c i a low X)).trans_eq
  rw [coeff,spinPrice,basePrice,edgeRatio,Nat.mul_comm 2 d.toNat,pow_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma price_unit (hu : 0 < U) (i : ℕ) (a : V d L) (low : Bool) (X : Occupation d L)
    (b c T : ℝ) :
    polaronR d U^2 * (T * G.basePrice U b c i a low X) =
      T / G.scale U 0 ^ 2 / G.scale U i ^ (2*d.toNat) * G.steep U b c i ^ 2 *
      G.strength U b c i low (G.u U X i a) * G.weightVolume U i a X := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hl := G.positive_scale hu i
  have hs := G.positive_scale hu 0
  rw [basePrice,edgeRatio,G.q_eq hu]
  field_simp

theorem node_estimate (hC : tailCost C) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (hs : 1 ≤ S) (hm : motion d ≤ S)
    (ht : G.scale U 0 ∈ Set.Icc S (S+1)) (hg : G.growth U)
    (hr : rateOK d U S) (hc₀ : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hA : Z.BoundsAt U C₀ ε L) (hcan : G.Canonical)
    (hk : ∀ i ≤ G.k, 12*G.scale U i ≤ G.steep U b c i * gap b i) :
    G.nodeBound Z U b c (totalPrice d C C₀) := by
  intro i hi a ha low X
  have h₀ := hs.trans ht.1
  have h₁ := G.scale_one h₀ hg hi
  have hK : 1 ≤ G.steep U b c i * (gap b i / 12) := by linarith only [hk i hi,h₁]
  have hq : motion d ≤ (G.q:ℝ) := by
    rw [G.q_eq hu]
    exact (hm.trans ht.1).trans (le_mul_of_one_le_right (G.positive_scale hu 0).le hr.1)
  refine le_trans ?_ (G.price_unit hu i a low X b c (totalPrice d C C₀)).le
  by_cases h2 : 2*G.q ≤ L
  · have hhop := G.hop_bound hcan h2 hi ha hu h₀ h₁ hb hc hr.1 hq hK low X
    have hterm := G.large_charge_bound hC hu hb hc h₁ ht.2 hr hc₀ hε hA hcan h2 hi ha hK low X
    change polaronR d U ^ 2 * (1/2 * moveSum (d := d) X (G.testAngle U b c i a low) +
      2 * oscSum Z (G.testAngle U b c i a low) X) ≤ _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [totalPrice]
    linarith only [hhop,hterm]
  · change price Z U (G.testAngle U b c i a low) X ≤ _
    rw [G.one_cube_price h2 hi ha hu Z b c low X]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (total_pos d hC hc₀).le
      (mul_nonneg (mul_nonneg (sq_nonneg _) (G.strength_nn _ _ _ _ _ _))
        (G.edge_nn hu _ _ _)))

theorem price_law (d : Dim) : CutoffPrice d := by
  intro C₀ hc₀
  obtain ⟨C,hC⟩ : ∃ C, tailCost C := uniform_tail
  refine ⟨totalPrice d C C₀,total_pos d hC hc₀,?_⟩
  intro b hb c hc
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (motion d),
    steep_large (d := d) hb.1 hc.1] with S hs hm hk
  filter_upwards [eventually_gt_atTop (0:ℝ),rate_growth d _ (large_pos d hs)] with U hu hr
  intro Z ε hε L inst _ hA G hcan ht hg
  exact G.node_estimate hC hu hb hc hs hm ht hg hr hc₀ hε hA hcan (hk U L G ht.1 hg)

end ExactHubbard.Layout

theorem ExactHubbard.cutoff_5_2_proved : ExactHubbard.cutoff_5_2 :=
  ExactHubbard.Layout.price_law
