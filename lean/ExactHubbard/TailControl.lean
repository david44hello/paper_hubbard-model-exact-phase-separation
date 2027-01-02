-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteBounds
public import ExactHubbard.ScaleLimit
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L r : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

lemma has_ground (Z : Interaction d) (U : ℝ) {n : ℕ} (hn : n ≤ 2 * torusSites d L) :
    ∃ ψ : Vec d L, ψ ∈ electronSector (V d L × Fin 2) n ∧
      ‖ψ‖ = 1 ∧ expect (Z.ham U L) ψ = Z.minimum U L n := by
  apply exists_groundVector
  obtain ⟨X,hX⟩ := exists_conf_card (V := V d L) (n := n)
    (by simpa [V,Site,torusSites] using hn)
  refine ⟨EuclideanSpace.single X (1:ℂ),?_,by simp⟩
  intro Y he
  have hne : Y ≠ X := fun h => he (h ▸ hX)
  simp [hne]

lemma matrix_bound {B : ℝ} {F : Family d L} (h₀ : F ∅ = 0)
    (hB : ∀ x, siteMass F x ≤ B) {ψ : Vec d L} (hψ : ‖ψ‖ = 1) :
    |expect (total F) ψ| ≤ torusSites d L * B := by
  have hw : weight 0 F ≤ B := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    simp only [zero_mul,Real.exp_zero,one_mul]
    exact hB x
  have h := bilin_cost (d := d) (total F) ψ ψ
  rw [hψ,one_mul,mul_one] at h
  exact h.trans (total_onorm h₀ hw le_rfl)

lemma lower_energy (hu : 0 < U) (hc : 0 < C₀) (hz : Z.Bounds U C₀ ε) :
    ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → B ≤ raw Z U L 0 := by
  refine ⟨-budget d U C₀ ε,?_⟩
  filter_upwards [hz.2.2] with L hL
  intro hl
  have : NeZero L := ⟨even_size_ne_zero hl⟩
  obtain ⟨ψ,_,hn,hg⟩ := has_ground Z U (Nat.zero_le (2 * torusSites d L))
  have h := matrix_bound (empty_pieces (hL hl))
    (mass_bound hu hc ((by decide : 3 ≤ 4).trans hl.1) (hL hl)) hn
  rw [pieces_total,hg] at h
  rw [raw_eq,le_div_iff₀ (torusSites_pos_real d)]
  linarith only [(abs_le.mp h).1]

lemma tail_mass (hA : Z.BoundsAt U C₀ ε L) (hr : 3 ≤ r) (x : V d L) :
    siteMass (tail r (pieces Z U L)) x ≤ ε * exchangeJ U / r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [le_div_iff₀ hp,siteMass,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun S _ => ?_) (hA.2.2.2 x)
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,ite_eq_left hx,tail]
    split
    · simp only [onorm,map_zero,norm_zero,zero_mul]
      positivity
    · rename_i hs
      have he : onsite d L U S = 0 := by
        refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
        rintro rfl; simp at hs; omega
      have ht : pieces Z U L S = restrict Z.tail L S := by
        rw [pieces,Pi.add_apply,Pi.add_apply,he,Pair.core_zero (by omega),
          Interaction.term,Pi.add_apply,(hA.2.2.1 S).1 (by omega),zero_add,zero_add,zero_add]
      have hv : (r:ℝ) ≤ S.card := by exact_mod_cast (by omega : r ≤ S.card)
      have hw : (1:ℝ) ≤ S.card := by exact_mod_cast (by omega : 1 ≤ S.card)
      rw [ht,mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hv.trans (le_self_pow₀ hw (by decide : (4:ℕ) ≠ 0))).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)) (onorm_nonneg _)
  · simp [hx]

def finiteOp (P : Recipe d) (L : ℕ) [NeZero L] : Op d L :=
  total (fun S : SetOfSites d L => localTerm P S)

theorem cutoff_error (hz : Z.Bounds U C₀ ε) (hA : Z.BoundsAt U C₀ ε L)
    (hr : 3 ≤ r) (hl : r < L) {ψ : Vec d L} (hψ : ‖ψ‖ = 1) :
    |expect (Z.ham U L) ψ - expect (finiteOp (finite Z U r) L) ψ| ≤
      torusSites d L * (ε * exchangeJ U / r) := by
  have h : finiteOp (finite Z U r) L = total (keep r (pieces Z U L)) := by
    unfold finiteOp
    exact congrArg total (funext (finite_eq U hz.1 hz.2.1 hr hl))
  rw [h,← pieces_total,← keep_add_tail r]
  unfold expect
  rw [LinearMap.add_apply,inner_add_right,Complex.add_re,add_sub_cancel_left]
  exact matrix_bound (by simp [tail]) (tail_mass hA hr) hψ

lemma finite_bounds (hu : 0 < U) (hc : 0 < C₀) (hz : Z.Bounds U C₀ ε)
    (hA : Z.BoundsAt U C₀ ε L) (hr : 3 ≤ r) (hl : r < L) :
    let A : Family d L := localTerm (finite Z U r)
    A ∅ = 0 ∧ ∀ x, siteMass A x ≤ budget d U C₀ ε := by
  refine ⟨by simp [finite_eq U hz.1 hz.2.1 hr hl,empty_pieces hA],?_⟩
  intro x
  apply le_trans _ (mass_bound hu hc (by omega) hA x)
  refine Finset.sum_le_sum fun S _ => ?_
  rw [finite_eq U hz.1 hz.2.1 hr hl]
  split_ifs <;> simp [onorm]

end ExactHubbard.Full
