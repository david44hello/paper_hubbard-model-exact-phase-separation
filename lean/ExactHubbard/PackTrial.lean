-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.ZPackTiles
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]

lemma trial_support (h2 : 2 ≤ L) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (n : Tiles d.toNat L M → ℕ) (φ : Tiles d.toNat L M → Vec d L)
    (hm : ∀ i, φ i ∈ electronSector (V d L × Fin 2) (n i))
    (hn : ∀ i, ‖φ i‖ = 1) :
    ∃ ψ : Vec d M, SuppSites (I.biUnion (tile (d := d.toNat) (L := L) (M := M))) ψ ∧
      ψ ∈ electronSector (V d M × Fin 2) (∑ i ∈ I, n i) ∧ ‖ψ‖ = 1 ∧
      ∀ i ∈ I, ∀ S : SetOfSites d M, S ⊆ tile (d := d.toNat) (L := L) (M := M) i →
      ∀ A : Op d M, LocalOn S A →
        expect A ψ = expect A (liftEmb (embTile i) (φ i)) := by
  let T := tile (d := d.toNat) (L := L) (M := M)
  induction I using Finset.induction_on with
  | empty =>
    let v : Vec d M := EuclideanSpace.single ∅ (1:ℂ)
    refine ⟨v,?_,?_,by simp [v],by simp⟩
    · intro X hx p hp
      have : X = ∅ := by by_contra h; simp [v,h] at hx
      simp [this] at hp
    · intro X hx
      have h : X ≠ ∅ := by intro he; simp [he] at hx
      simp [v,h]
  | @insert i I hi ih =>
    obtain ⟨u,hs,he,hu,hg⟩ := ih
    let v := liftEmb (embTile i) (φ i)
    have hv : SuppSites (T i) v := by
      rw [show T i = _ from (image_embTile_eq_tile h2 hbig i).symm]
      exact liftEmb_suppSites _ _
    have hvn : ‖v‖ = 1 := (norm_liftEmb _ _).trans (hn i)
    have dis (j) (hj : j ∈ I) : Disjoint (T j) (T i) :=
      tiles_disjoint d.toNat h2 (Set.mem_univ _) (Set.mem_univ _) (fun h => hi (h ▸ hj))
    have hd : Disjoint (I.biUnion T) (T i) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (dis j hj) hxj hy
    have hvu := hs.to_compl hd
    refine ⟨fockJoin (T i) v u,?_,?_,?_,?_⟩
    · rw [Finset.biUnion_insert]; exact fockJoin_suppSites hs
    · rw [Finset.sum_insert hi]
      exact fockJoin_mem_electronSector _ (liftEmb_mem_electronSector _ (hm i)) he
    · rw [norm_fockJoin _ hv hvu,hvn,hu,one_mul]
    · intro j hj S hS A hA
      rcases Finset.mem_insert.mp hj with rfl|hj
      · unfold expect
        rw [hA.fockJoin_left hS,inner_fockJoin _ hv hvu,inner_self_eq_norm_sq_to_K,hu]
        simp [v]
      · rw [← hg j hj S hS A hA]
        unfold expect
        rw [hA.fockJoin_right ((dis j hj).mono_left hS),inner_fockJoin _ hv hvu,
          inner_self_eq_norm_sq_to_K,hvn]
        simp

theorem trial (h2 : 2 ≤ L) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (n : Tiles d.toNat L M → ℕ) (φ : Tiles d.toNat L M → Vec d L)
    (hm : ∀ i, φ i ∈ electronSector (V d L × Fin 2) (n i))
    (hn : ∀ i, ‖φ i‖ = 1) :
    ∃ ψ : Vec d M, ψ ∈ electronSector (V d M × Fin 2) (∑ i ∈ I, n i) ∧ ‖ψ‖ = 1 ∧
      ∀ i ∈ I, ∀ S : SetOfSites d M, S ⊆ tile (d := d.toNat) (L := L) (M := M) i →
      ∀ A : Op d M, LocalOn S A →
        expect A ψ = expect A (liftEmb (embTile i) (φ i)) := by
  obtain ⟨ψ,_,hψ⟩ := trial_support h2 hbig I n φ hm hn
  exact ⟨ψ,hψ⟩

end ExactHubbard.Full
