-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Selection
public import ExactHubbard.ScaleChoice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t : ℝ} {P : Setup d ν}

def Plan.base (W : Plan P U) := (W.q:ℝ) / polaronR d U

structure Scale (W : Plan P U) (t : ℝ) where
  k : ℕ
  hk : 1 ≤ k
  m : ℕ → ℕ
  start : m 0 = 1
  positive : ∀ i, 0 < m i
  nested : ∀ i, m i ∣ m (i+1)
  growth : ∀ i < k, ((m i:ℝ)*W.base)^10 ≤ (m (i+1):ℝ)*W.base ∧
    (m (i+1):ℝ)*W.base ≤ ((m i:ℝ)*W.base)^100
  size : (m k:ℝ)*W.base ∈ Set.Icc t (2*t)

theorem available (P : Setup d ν) :
    ∀ᶠ t : ℝ in atTop, ∀ U : ℝ, ∀ W : Plan P U, Nonempty (Scale W t) := by
  obtain ⟨t₀,_,h⟩ := ProbeScale.scale_choice_uniform (T := P.S+1)
    (by linarith only [P.hs]) 1
  filter_upwards [eventually_ge_atTop t₀] with t ht
  intro U W
  obtain ⟨k,hk,m,h₀,hp,hn,hg,hs⟩ := h t ht W.base (P.hs.trans W.hbase.1) W.hbase.2
  exact ⟨⟨k,hk,m,h₀,hp,hn,hg,hs⟩⟩

lemma Plan.pos (W : Plan P U) : 0 < U := by linarith only [W.hu]

namespace Scale
variable {W : Plan P U} (T : Scale W t)

def Q : ℕ := T.m T.k * W.q
def ℓ : ℝ := (T.m T.k:ℝ) * W.base

lemma Qpos : 0 < T.Q := Nat.mul_pos (T.positive _) W.hq

lemma side_eq : T.ℓ * polaronR d U = T.Q := by
  rw [ℓ,Plan.base,mul_assoc,div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d W.pos).ne',
    Q,Nat.cast_mul]

lemma layout {L : ℕ} [NeZero L] (hl : 2 * W.q ≤ L) (hd : T.Q ∣ L) :
    ∃ G : Layout d L, G.Canonical ∧ G.Suitable U P.S P.ρ P.M T.k ∧ G.q = W.q ∧
      G.scale U 0 = W.base ∧ G.sideAt T.k = T.Q ∧ G.scale U T.k = T.ℓ := by
  let grid := symGrid d L W.q ((dvd_mul_left W.q (T.m T.k)).trans hd) hl
  let _ := Fintype.toEncodable (V d L)
  let G : Layout d L :=
    ⟨W.q,T.k,P.M,T.m,T.start,T.nested,T.positive,hd,grid,Encodable.encode,Encodable.encode_injective⟩
  have hsc (i : ℕ) : G.scale U i = T.m i * W.base := by
    change ((T.m i * W.q : ℕ):ℝ) / polaronR d U = _
    rw [Nat.cast_mul,mul_div_assoc]; rfl
  have hzero : G.scale U 0 = W.base := by rw [hsc,T.start,Nat.cast_one,one_mul]
  have hg : G.growth U := by
    intro i hi
    rw [hsc,hsc]
    exact T.growth i hi
  have hr : (G.M:ℝ)+2 ≤ G.scale U 0 := by
    rw [hzero]
    exact P.hroom.trans W.hbase.1
  have hs : G.scale U 0 ∈ Set.Icc P.S (P.S+1) := hzero.symm ▸ W.hbase
  exact ⟨G,fun _ => rfl,⟨rfl,rfl,hs,hg,W.hper,G.large_room hg hr⟩,rfl,hzero,rfl,hsc _⟩

end Scale

end ExactHubbard.Space
