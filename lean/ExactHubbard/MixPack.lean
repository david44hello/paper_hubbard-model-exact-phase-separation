-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PackingCost
public import ExactHubbard.PackTrial
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {Z : Interaction d} {U C₀ ε : ℝ}

theorem templates (hu : 0 < U) (hc : 0 < C₀) (he : 0 ≤ ε) (hz : Z.Bounds U C₀ ε) :
    Templates d (budget d U C₀ ε) (raw Z U) := by
  intro δ hd
  obtain ⟨r,hr,hδ,hscale⟩ := chosen_cut d U C₀ ε hd
  filter_upwards [hz.2.2,hscale] with L hL hs
  intro hl n hn m hm
  have : NeZero L := ⟨even_size_ne_zero hl⟩
  obtain ⟨hs₁,hs₂⟩ := hs
  filter_upwards [hz.2.2,eventually_ge_atTop (L+2)] with M hM hbig
  intro ht q p hqp
  have : NeZero M := ⟨even_size_ne_zero ht⟩
  have h2 : 2 ≤ L := by have := hl.1; omega
  let B := boxCount d.toNat L M
  have hcardT : Fintype.card (Tiles d.toNat L M) = B := by simp [Tiles, B, boxCount]
  obtain ⟨A₁, -, hA₁⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Tiles d.toNat L M))) (n := q)
    (by rw [Finset.card_univ, hcardT]; omega)
  obtain ⟨A₂, hA₂_sub, hA₂⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ \ A₁ : Finset (Tiles d.toNat L M))) (n := p)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcardT, hA₁]; omega)
  have hdisj12 : Disjoint A₁ A₂ :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp (hA₂_sub hi2)).2 hi1
  let I := A₁ ∪ A₂
  have hI_card : I.card = q + p := by
    rw [Finset.card_union_of_disjoint hdisj12, hA₁, hA₂]
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  obtain ⟨hbi_card, hILM⟩ := card_biUnion_tiles h2 hbig I
  rw [hI_card] at hbi_card hILM
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  have hR_card : Rset.card = M ^ d.toNat - (q + p) * L ^ d.toNat := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
  have hvol : (q+p)*torusSites d L ≤ torusSites d M := hILM
  constructor
  · calc
      _ ≤ q*(2*torusSites d L) + p*(2*torusSites d L) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hn) (Nat.mul_le_mul_left _ hm)
      _ = 2*((q+p)*torusSites d L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hvol
  let k := fun i => if i ∈ A₁ then n else m
  have hsum : ∑ i ∈ I, k i = q*n+p*m := by
    rw [Finset.sum_union hdisj12]
    have hk₁ : ∀ i ∈ A₁, k i = n := fun i hi => ite_eq_left hi
    have hk₂ : ∀ i ∈ A₂, k i = m := fun i hi => ite_eq_right (Finset.disjoint_right.mp hdisj12 hi)
    rw [Finset.sum_congr rfl hk₁,Finset.sum_congr rfl hk₂,Finset.sum_const,Finset.sum_const,
      hA₁,hA₂,smul_eq_mul,smul_eq_mul]
  obtain ⟨x,hx,hx₁,hxg⟩ := has_ground Z U hn
  obtain ⟨y,hy,hy₁,hyg⟩ := has_ground Z U hm
  let φ := fun i => if i ∈ A₁ then x else y
  have hφ (i) : φ i ∈ electronSector (V d L × Fin 2) (k i) := by
    unfold φ k; split <;> assumption
  have hφ₁ (i) : ‖φ i‖ = 1 := by unfold φ; split <;> assumption
  obtain ⟨ψ,hψ,hψ₁,hψT⟩ := trial h2 hbig I k φ hφ hφ₁
  rw [hsum] at hψ
  have hmin : Z.minimum U M (q*n+p*m) ≤ expect (Z.ham U M) ψ :=
    variational _ hψ hψ₁
  have hcut := (abs_le.mp (cutoff_error hz (hM ht) hr (by omega) hψ₁)).2
  have hcost := packed_le (fits_finite U hr hz.1 hz.2.1)
    (finite_bounds hu hc hz (hL hl) hr (by omega))
    (finite_bounds hu hc hz (hM ht) hr (by omega)) hl hs₁ hbig I φ hφ₁ hψ₁ hψT
  let w := fun i => expect (Z.ham U L) (φ i) + torusSites d L * δ
  have hw : ∑ i ∈ I, w i =
      (q:ℝ)*(Z.minimum U L n + torusSites d L*δ) + p*(Z.minimum U L m + torusSites d L*δ) := by
    have hw₁ : ∀ i ∈ A₁, w i = Z.minimum U L n + torusSites d L*δ := by
      intro i hi; simp only [w,φ,ite_eq_left hi,hxg]
    have hw₂ : ∀ i ∈ A₂, w i = Z.minimum U L m + torusSites d L*δ := by
      intro i hi; simp only [w,φ,ite_eq_right (Finset.disjoint_right.mp hdisj12 hi),hyg]
    rw [Finset.sum_union hdisj12,Finset.sum_congr rfl hw₁,Finset.sum_congr rfl hw₂,
      Finset.sum_const,Finset.sum_const,hA₁,hA₂,nsmul_eq_mul,nsmul_eq_mul]
  have hcomp := hcost.trans (add_le_add_left
    (Finset.sum_le_sum (s := I) fun i _ => tile_cost hu hc he hz (hL hl) hr hs₁ hδ hs₂ (hφ₁ i)) _)
  have hR : (Rset.card:ℝ) = (torusSites d M:ℝ) - (q+p:ℝ)*torusSites d L := by
    rw [hR_card,Nat.cast_sub hILM,Nat.cast_mul,Nat.cast_add]; rfl
  unfold w at hw
  rw [hw,hR] at hcomp
  have hxδ := mul_le_mul_of_nonneg_left (hδ.trans (half_le_self hd.le))
    (torusSites_pos_real (L := M) d).le
  rw [raw_eq,raw_eq,raw_eq,← normalization]
  refine div_le_div_of_nonneg_right ?_ (torusSites_pos_real d).le
  linarith only [hmin,hcut,hcomp,hxδ]

end ExactHubbard.Full
