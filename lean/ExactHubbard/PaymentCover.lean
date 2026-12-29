-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SignedPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ : ℝ} {a x : V d L} {ψ : Vec d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}
variable {z : V d L} {B : V d L → ℝ}

def contactCost (s : G.Record) (a z : V d L) : ℝ :=
  if G.kind s a = .full ∧ G.kind s z = .void ∧ torusMaxDist a z ≤ G.q then 1 else 0

def mixedCost (U : ℝ) (s : G.Record) (ψ : Vec d L) (a : V d L) :=
  if G.kind s a = .low then G.signedSize U a ψ else 0

lemma payment_split (U : ℝ) (s : G.Record) (hn : ‖ψ‖ = 1) :
    G.payment U s ψ = (∑ a ∈ G.centers 0, G.mixedCost U s ψ a) +
      ∑ a ∈ G.centers 0, ∑ z ∈ G.centers 0, G.contactCost s a z := by
  have hs : ∑ X, ‖ψ X‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq,hn,one_pow]
  let S := G.centers 0
  change (∑ X, ‖ψ X‖^2 * ((∑ a ∈ S, G.mixCost U s X a) +
    ∑ a ∈ S, ∑ z ∈ S, G.contactCost s a z)) = _
  rw [show (∑ X, ‖ψ X‖^2 * ((∑ a ∈ S, G.mixCost U s X a) +
      ∑ a ∈ S, ∑ z ∈ S, G.contactCost s a z)) =
      (∑ X, ∑ a ∈ S, ‖ψ X‖^2 * G.mixCost U s X a) +
        ∑ a ∈ S, ∑ z ∈ S, G.contactCost s a z by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,one_mul]]
  rw [Finset.sum_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
  by_cases hk : G.kind s a = .low
  · simp only [mixCost,mixedCost,hk,ite_true,mul_add,mul_one,Finset.sum_add_distrib,hs,signedSize]
  simp [mixCost,mixedCost,hk]

lemma adjacent_sum (ha : a ∈ G.centers 0) (B : V d L → ℝ) (hb : 0 ≤ B a) :
    (∑ z ∈ G.centers 0, if torusMaxDist a z ≤ G.q then B a else 0) ≤
      (3:ℝ)^d.toNat * B a := by
  let S := (G.centers 0).filter fun z => torusMaxDist a z ≤ G.q
  have hh : S ⊆ neighborhood d G.q 1 a := by
    intro z hz
    obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
    rw [G.centers_zero] at ha hz
    exact (mem_neighborhood_iff G.grid.positive G.grid.divides ha hz).mpr
      (by rw [one_mul,torusMaxDist_comm]; exact hd)
  have hc : (S.card:ℝ) ≤ 3^d.toNat := by
    exact_mod_cast (Finset.card_le_card hh).trans (neighborhood_card a)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb

lemma contact_endpoints (ha : a ∈ G.centers 0) (hz : z ∈ G.centers 0)
    (hf : G.kind s a = .full) (hv : G.kind s z = .void) (hd : torusMaxDist a z ≤ G.q) :
    a ∈ G.contour s ∧ z ∈ G.contour s :=
  ⟨Finset.mem_filter.mpr ⟨ha,Or.inr ⟨z,hz,hd,Or.inl ⟨hf,hv⟩⟩⟩,
    Finset.mem_filter.mpr ⟨hz,Or.inr ⟨a,ha,by rwa [torusMaxDist_comm],Or.inr ⟨hv,hf⟩⟩⟩⟩

def incidenceFactor (d : Dim) := 1+2*(3:ℝ)^d.toNat

theorem payment_cover (s : G.Record) (hn : ‖ψ‖ = 1) (hB : ∀ a ∈ G.contour s, 0 ≤ B a)
    (hm : ∀ a ∈ G.contour s, G.kind s a = .low → G.signedSize U a ψ ≤ B a)
    (hp : ∀ a ∈ G.contour s, ∀ z ∈ G.contour s, G.kind s a = .full → G.kind s z = .void →
      torusMaxDist a z ≤ G.q → 1 ≤ B a + B z) :
    G.payment U s ψ ≤ incidenceFactor d * ∑ a ∈ G.contour s, B a := by
  let Q := G.centers 0
  let b (a) := if a ∈ G.contour s then B a else 0
  have hb (a) : 0 ≤ b a := by unfold b; split; exact hB _ (by assumption); exact le_rfl
  let f (a z) := if torusMaxDist a z ≤ G.q then b a else 0
  have hsum : ∑ a ∈ Q, b a = ∑ a ∈ G.contour s, B a := by
    unfold b
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))) fun _ _ => rfl
  have h₁ (a) (ha : a ∈ Q) : G.mixedCost U s ψ a ≤ b a := by
    by_cases h : G.kind s a = .low
    · have hx : a ∈ G.contour s := Finset.mem_filter.mpr ⟨ha,Or.inl h⟩
      simpa [mixedCost,b,h,hx] using hm a hx h
    simpa [mixedCost,h] using hb a
  have h₂ (a) (ha : a ∈ Q) (z) (hz : z ∈ Q) : G.contactCost s a z ≤ f a z + f z a := by
    unfold contactCost f
    rw [torusMaxDist_comm z a]
    split
    · rename_i h
      obtain ⟨hc,hc'⟩ := G.contact_endpoints ha hz h.1 h.2.1 h.2.2
      simpa [b,hc,hc',h.2.2] using hp a hc z hc' h.1 h.2.1 h.2.2
    split
    · exact add_nonneg (hb a) (hb z)
    norm_num
  have h₃ : (∑ a ∈ Q, ∑ z ∈ Q, f a z) ≤ (3:ℝ)^d.toNat * ∑ a ∈ Q, b a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => G.adjacent_sum ha b (hb a)
  rw [G.payment_split _ _ hn,← hsum]
  refine (add_le_add (Finset.sum_le_sum h₁) (Finset.sum_le_sum fun a ha =>
    Finset.sum_le_sum (h₂ a ha))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a z => f z a)]
  unfold incidenceFactor
  linarith only [h₃]

end ExactHubbard.Layout
