-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadCollar
public import ExactHubbard.UniformLeaf
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U b c₅ : ℝ} (G : Layout d L)
  {s : G.Record} {X : Occupation d L}

def nearSites (s : G.Record) := (G.collar s G.M).biUnion (cube G.q)

def collarFactor (d : Dim) (M : ℕ) := 2 * (3:ℝ)^d.toNat * (M:ℝ)^d.toNat

lemma collar_subset (s : G.Record) : G.collar s G.M ⊆ corners d L G.q := by
  rw [← G.centers_zero]
  exact Finset.filter_subset _ _

lemma collar_volume (U : ℝ) (s : G.Record) :
    regionVol (d := d) U (G.nearSites s) = (G.collar s G.M).card * G.scale U 0 ^ d.toNat := by
  have hd : Set.PairwiseDisjoint (↑(G.collar s G.M) : Set (V d L)) (cube G.q) :=
    fun _ hx _ hy hne => Whitney.disjoint_cube_of_ne_corners G.grid.divides
      (G.collar_subset s hx) (G.collar_subset s hy) hne
  rw [regionVol,nearSites,Finset.card_biUnion hd]
  simp_rw [cube_card G.q (Nat.le_of_dvd (NeZero.pos L) G.grid.divides)]
  rw [Finset.sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,scale,sideAt,G.base,one_mul,
    div_pow,mul_div_assoc]

lemma collar_mean (U : ℝ) (s : G.Record) (hM : 1 ≤ G.M)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    ((G.collar s G.M).card:ℝ) ≤ collarFactor d G.M * G.payment U s ψ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun X _ =>
    mul_le_mul_of_nonneg_left (G.collar_bound U s X hM) (sq_nonneg ‖ψ X‖)
  rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at h
  unfold payment collarFactor
  rw [Finset.mul_sum]
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => by ring)

lemma volume_price (hu : 0 < U) (s : G.Record) (hM : 1 ≤ G.M)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    regionVol (d := d) U (G.nearSites s) ≤
      collarFactor d G.M * G.scale U 0 ^ d.toNat * G.payment U s ψ := by
  rw [G.collar_volume,mul_right_comm (collarFactor d G.M)]
  exact mul_le_mul_of_nonneg_right (G.collar_mean U s hM hn) (pow_pos (G.positive_scale hu _) _).le

lemma charge_in_collar (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) {x : V d L} (h : x ∈ G.collar s G.M) :
    1 + |G.u U X 0 x| ≤ 4 + G.mixCost U s X x := by
  obtain ⟨hr,hk⟩ := G.read_collar hs h
  have h₁ := hx 0 (Nat.zero_le _) x (Finset.mem_filter.mp h).1
  have ht : margin b 0 = b := by norm_num [margin]
  rw [mixCost,hk]
  cases he : G.tag s 0 x <;> simp only [he,ht] at hr h₁ <;>
    simp [markKind]
  · rw [abs_of_nonneg (by linarith only [h₁.1,hb.2] : 0 ≤ G.u U X 0 x)]
    linarith only [h₁.2,hb.2]
  · linarith only [h₁,hb.2]

theorem count_in_collar (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hM : 1 ≤ G.M) :
    ∑ x ∈ G.collar s G.M, (1 + |G.u U X 0 x|) ≤
      (4 * collarFactor d G.M + 1) * G.pay U s X (G.centers 0) := by
  have h := Finset.sum_le_sum fun x hh => G.charge_in_collar hs hx hb (x := x) hh
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h ⊢
  have hh : (∑ x ∈ G.collar s G.M, G.mixCost U s X x) ≤ G.pay U s X (G.centers 0) :=
    le_trans (le_add_of_nonneg_right (b := ∑ x ∈ G.collar s G.M, ∑ y ∈ G.collar s G.M,
      if G.kind s x = .full ∧ G.kind s y = .void ∧ torusMaxDist x y ≤ G.q then (1:ℝ) else 0)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity))
      (G.pay_mono U s X (Finset.filter_subset _ _))
  unfold collarFactor
  linarith only [h,hh,G.collar_bound U s X hM]

end ExactHubbard.Layout
