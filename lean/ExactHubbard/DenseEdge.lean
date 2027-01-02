-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RadiusCriterion
public import ExactHubbard.TorusRead
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore Absorb
variable {L r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {I : Region d L}
    {U : ℝ} {ψ : Vec d L}

lemma edge_in_gap {A : Region d L} (h : Gap (d := d) I A) :
    edgeLayer (d := d) I ⊆ expandTwo (d := d) (I ∪ A)ᶜ := by
  intro x hx
  obtain ⟨hx,y,hy,hy'⟩ := Finset.mem_filter.mp hx
  have he {a b : V d L} (ha : a ∈ I) (hb : b ∉ I)
      (hab : (torusGraph d.toNat L).Adj a b) : b ∈ (I ∪ A)ᶜ := by
    simp only [Finset.mem_compl,Finset.mem_union,not_or]
    exact ⟨hb,fun hh => h.space a ha b hh hab⟩
  have near {a : V d L} (ha : a ∉ I) (hxa : (torusGraph d.toNat L).Adj x a) :
      x ∈ expandTwo (d := d) (I ∪ A)ᶜ :=
    Finset.mem_biUnion.mpr ⟨a,he hx ha hxa,Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (by simpa using hxa.symm))⟩
  rcases hy' with ha|⟨z,hxz,hzy⟩
  · exact near hy ha
  by_cases hz : z ∈ I
  · refine Finset.mem_biUnion.mpr ⟨y,he hz hy hzy,Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,?_,?_⟩))⟩
    · simpa using hzy.symm
    · simpa using hxz.symm
  exact near hz hxz

lemma dense_edge (hq : 2 ≤ G.q) (hu : 0 < U) (hU : 128 * (272*(d.toNat:ℝ)) ≤ U)
    (hn : ‖ψ‖ = 1) (hr : 10 ≤ r) (hM : r+3 ≤ G.M)
    (t : Draw d G.q) (hi : G.NearDense s r I) :
    let f := G.cleared s t hu (Pure (d := d) ψ hn)
    272 * d.toNat * polaronR d U ^ 2 * f.avg (localDoublons (edgeLayer (d := d) I)) ≤
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 := by
  let A := G.lowSide s t
  let φ := Pure (d := d) ψ hn
  have he : edgeLayer (d := d) I ⊆ G.nearSites s :=
    (edge_in_gap (G.dense_gap hi hr t)).trans
      (G.sites_near (r := r+2+1) hM
        (G.expanded_collar hq (fun _ => G.complement_collar hi hr t)))
  have hd := (double_total_falls (pad A hu) φ _).trans (D_subset φ he)
  have hh := mul_le_mul_of_nonneg_right hU
    (mul_nonneg (sq_nonneg (polaronR d U)) (D_pos φ (G.nearSites s)))
  intro f
  rw [pure_D U _ hn]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 272*(d.toNat:ℝ)*polaronR d U ^ 2)).trans ?_
  unfold φ at *
  linarith only [hh]

lemma dense_proper (hs : ¬ G.Solid s) (r : ℕ) : (G.dense s r)ᶜ.Nonempty := by
  by_contra h
  apply hs
  left
  intro x hx
  have hx' : x ∈ G.dense s r := by
    by_contra hn
    exact h ⟨x,Finset.mem_compl.mpr hn⟩
  have hc := (G.mem_sites_iff (G.centers_core s .full r) x).mp hx'
  have hxc : x ∈ corners d L G.q := by rwa [← G.centers_zero]
  have he : G.foot x = x :=
    (cornerOf_eq_iff G.grid.divides x hxc).mpr (Whitney.self_mem_cube G.grid.positive x)
  rw [he] at hc
  exact G.core_kind hx (Finset.mem_filter.mp hc).2

lemma dense_net {b C₀ ε δ T : ℝ} {Z : Interaction d} {H : Contacts Z U b}
    (hZ : Z.BoundsAt U C₀ ε L) (hq : 2 ≤ G.q) (hu : 0 < U)
    (hU : 128 * (272*(d.toNat:ℝ)) ≤ U) (hn : ‖ψ‖ = 1) (hr : 10 ≤ r) (hM : r+3 ≤ G.M)
    (t : Draw d G.q) (κ : V d L → ℝ) (π : Law (Region d L))
    (hi : ∀ I, 0 < π.weight I → G.NearDense s r I)
    (hδ : 0 ≤ δ)
    (h : let f := G.cleared s t hu (Pure (d := d) ψ hn)
         (G.dense s r).Nonempty →
         -H.p * π.mean (vol d (polaronR d U)) - δ * volume d U L ≤
           π.mean (denseRhs f Z U H.a₀ H.m ε (272*d.toNat) κ) + T)
    (hz : G.dense s r = ∅ → T = 0) :
    let f := G.cleared s t hu (Pure (d := d) ψ hn)
    0 ≤ π.mean (net H ε f κ) + T +
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 + δ * volume d U L := by
  intro f
  let D := nearDoublons (d := d) U (G.nearSites s) ψ / 128
  have h₁ : π.mean (denseRhs f Z U H.a₀ H.m ε (272*d.toNat) κ) ≤
      π.mean (fun I => net H ε f κ I + (-H.p) * vol d (polaronR d U) I + D) := by
    apply π.mean_le
    intro I hI
    have he := G.dense_edge hq hu hU hn hr hM t (hi I hI)
    dsimp only [D,f,denseRhs,net] at he ⊢
    change _ ≤ _ + -H.p * regionVol (d := d) U I + _
    linarith only [he]
  rw [Law.mean_add,Law.mean_add,Law.mean_scale,Law.mean_const] at h₁
  by_cases ho : (G.dense s r).Nonempty
  · dsimp only [D,f] at h₁ ⊢
    linarith only [h₁,h ho]
  have h0 := Finset.not_nonempty_iff_eq_empty.mp ho
  have ht : 0 ≤ π.mean (net H ε f κ) := by
    rw [← π.mean_const 0]
    refine π.mean_le fun I hI => ?_
    have hi' : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨_,y,hy,_⟩ := Finset.mem_filter.mp ((hi I hI).1 hx)
      simp [h0] at hy
    simp [hi',net,Coherent.empty_energy hZ,regionVol,cost]
  have hd : 0 ≤ nearDoublons (d := d) U (G.nearSites s) ψ := by
    rw [pure_D U _ hn]
    exact mul_nonneg (by positivity) (D_pos _ _)
  rw [hz h0,add_zero]
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hu) _)
  positivity

end ExactHubbard.Layout
