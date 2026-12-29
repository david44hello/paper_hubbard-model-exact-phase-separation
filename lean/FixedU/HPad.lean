-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPacking
public import FixedU.ThermoH
public import FixedU.SpatialCore
public import FixedU.MixedZ
public import FixedU.Relabel
public import WeakExchange.PadLimit
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro WeakExchange
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace HPad

section FockExtension

variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]

/-- Lift a site injection `e : W₁ ↪ W₂` to spin-orbital pairs `W₁ × Fin 2 ↪ W₂ × Fin 2`. -/
def padOrb (e : W₁ ↪ W₂) : W₁ × Fin 2 ↪ W₂ × Fin 2 :=
  e.prodMap (Function.Embedding.refl (Fin 2))

omit [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂] in
@[simp] lemma padOrb_apply (e : W₁ ↪ W₂) (x : W₁) (σ : Fin 2) :
    padOrb e (x, σ) = (e x, σ) := rfl

/-- Embedding of sites into spin-up (`0 : Fin 2`) orbitals. -/
def upEmb (W : Type*) : W ↪ W × Fin 2 :=
  ⟨fun y => (y, (0 : Fin 2)), fun _ _ h => (Prod.mk.inj h).1⟩

/-- Fixed single up-spin electron on every site outside `Set.range e`. -/
def padRest (e : W₁ ↪ W₂) : Finset (W₂ × Fin 2) :=
  (Finset.univ \ Finset.univ.map e).map (upEmb W₂)

omit [DecidableEq W₁] in
lemma mem_padRest (e : W₁ ↪ W₂) {p : W₂ × Fin 2} :
    p ∈ padRest e ↔ p.1 ∉ Set.range e ∧ p.2 = 0 := by
  rcases p with ⟨y, σ⟩
  simp only [padRest, upEmb, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Set.mem_range]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨rfl, hσ⟩ := Prod.mk.inj h
    exact ⟨hz, hσ.symm⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨y, hy, rfl⟩

omit [DecidableEq W₁] in
lemma card_padRest (e : W₁ ↪ W₂) :
    (padRest e).card = Fintype.card W₂ - Fintype.card W₁ := by
  rw [padRest, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_map, Finset.card_univ]

omit [DecidableEq W₁] in
lemma padOrb_notMem_padRest (e : W₁ ↪ W₂) (q : W₁ × Fin 2) :
    padOrb e q ∉ padRest e := by
  rw [mem_padRest]
  exact fun h => h.1 ⟨q.1, rfl⟩

omit [DecidableEq W₁] in
lemma disjoint_map_padRest (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) :
    Disjoint (S.map (padOrb e)) (padRest e) := by
  rw [Finset.disjoint_left]
  intro p hp
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
  exact padOrb_notMem_padRest e q

/-- Extend an occupation set on `W₁` to `W₂` by placing a single spin-up electron on each new site. -/
def padConf (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) : Finset (W₂ × Fin 2) :=
  S.map (padOrb e) ∪ padRest e

omit [DecidableEq W₁] in
@[simp] lemma padOrb_mem_padConf (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) (q : W₁ × Fin 2) :
    padOrb e q ∈ padConf e S ↔ q ∈ S := by
  simp [padConf, padOrb_notMem_padRest e q]

omit [DecidableEq W₁] in
@[simp] lemma pair_mem_padConf (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) (x : W₁) (σ : Fin 2) :
    (e x, σ) ∈ padConf e S ↔ (x, σ) ∈ S :=
  padOrb_mem_padConf e S (x, σ)

omit [DecidableEq W₁] in
lemma mem_padConf_of_notMem_range (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2))
    {y : W₂} (hy : y ∉ Set.range e) (σ : Fin 2) :
    (y, σ) ∈ padConf e S ↔ σ = 0 := by
  have hnot : (y, σ) ∉ S.map (padOrb e) := by
    rw [Finset.mem_map]
    rintro ⟨⟨x, τ⟩, -, h⟩
    exact hy ⟨x, (Prod.mk.inj h).1⟩
  simp [padConf, hnot, mem_padRest, hy]

omit [DecidableEq W₁] in
lemma padConf_inj (e : W₁ ↪ W₂) : Function.Injective (padConf e) := by
  intro S₁ S₂ h
  ext q
  rw [← padOrb_mem_padConf e S₁, h, padOrb_mem_padConf e S₂]

omit [DecidableEq W₁] in
lemma card_padConf (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) :
    (padConf e S).card = S.card + (Fintype.card W₂ - Fintype.card W₁) := by
  rw [padConf, Finset.card_union_of_disjoint (disjoint_map_padRest e S),
    Finset.card_map, card_padRest]

lemma erase_padConf (e : W₁ ↪ W₂) (b : W₁ × Fin 2) (S : Finset (W₁ × Fin 2)) :
    (padConf e S).erase (padOrb e b) = (S.erase b).map (padOrb e) ∪ padRest e := by
  ext p
  simp only [padConf, Finset.mem_erase, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨hp, ⟨q, hq, rfl⟩ | hrest⟩
    · exact Or.inl ⟨q, ⟨fun hqb => hp (congrArg (padOrb e) hqb), hq⟩, rfl⟩
    · exact Or.inr hrest
  · rintro (⟨q, ⟨hqb, hq⟩, rfl⟩ | hrest)
    · exact ⟨fun hp => hqb ((padOrb e).injective hp), Or.inl ⟨q, hq, rfl⟩⟩
    · exact ⟨fun hp => padOrb_notMem_padRest e b (hp ▸ hrest), Or.inr hrest⟩

lemma hopTo_padConf (e : W₁ ↪ W₂) (a b : W₁ × Fin 2) (S : Finset (W₁ × Fin 2)) :
    hopTo (padOrb e a) (padOrb e b) (padConf e S) = padConf e (hopTo a b S) := by
  unfold hopTo
  rw [erase_padConf, padConf, Finset.map_insert, Finset.insert_union]

/-- Sign rule on `W₁ × Fin 2` induced by restricting a sign rule on `W₂ × Fin 2` along `padOrb e`. -/
def pullOrbSign (e : W₁ ↪ W₂) (s : SignRule (W₂ × Fin 2)) : SignRule (W₁ × Fin 2) where
  sgn j i := s.sgn (padOrb e j) (padOrb e i)
  sq_one _ _ := s.sq_one _ _
  anti _ _ h := s.anti _ _ fun h' => h ((padOrb e).injective h')

/-- Product of Jordan--Wigner signs from the fixed occupied background `padRest e` against `padOrb e a`. -/
def restOrbSign (e : W₁ ↪ W₂) (s : SignRule (W₂ × Fin 2)) (a : W₁ × Fin 2) : ℝ :=
  ∏ k ∈ padRest e, s.sgn k (padOrb e a)

omit [DecidableEq W₁] in
lemma restOrbSign_mul_self (e : W₁ ↪ W₂) (s : SignRule (W₂ × Fin 2)) (a : W₁ × Fin 2) :
    restOrbSign e s a * restOrbSign e s a = 1 :=
  prod_mul_self_eq_one _ _ fun k => s.sq_one k (padOrb e a)

lemma hopAmp_padConf (e : W₁ ↪ W₂) (s : SignRule (W₂ × Fin 2))
    (a b : W₁ × Fin 2) (S : Finset (W₁ × Fin 2)) :
    hopAmp s (padOrb e a) (padOrb e b) (padConf e S) =
      restOrbSign e s a * restOrbSign e s b * hopAmp (pullOrbSign e s) a b S := by
  unfold hopAmp restOrbSign
  rw [erase_padConf, Finset.prod_union (disjoint_map_padRest e (S.erase b)),
    Finset.prod_map, Finset.prod_mul_distrib (s := padRest e)]
  dsimp only [pullOrbSign]
  ring

/-- Existence of a `±1` diagonal fermionic gauge reconciling `stdSign (W₁ × Fin 2)` with the
padded configuration signs under `stdSign (W₂ × Fin 2)`. -/
lemma exists_padGauge (e : W₁ ↪ W₂) :
    ∃ g : Finset (W₁ × Fin 2) → ℝ, (∀ S, g S * g S = 1) ∧
      ∀ a b S, b ∈ S → a ∉ S →
        hopAmp (stdSign (W₂ × Fin 2)) (padOrb e a) (padOrb e b) (padConf e S) =
          g (hopTo a b S) * g S * hopAmp (stdSign (W₁ × Fin 2)) a b S := by
  obtain ⟨g₀, hg₀, hhop₀⟩ :=
    hopAmp_gauge (stdSign (W₁ × Fin 2)) (pullOrbSign e (stdSign (W₂ × Fin 2)))
  let w := restOrbSign e (stdSign (W₂ × Fin 2))
  have hw : ∀ c, w c * w c = 1 := restOrbSign_mul_self e (stdSign (W₂ × Fin 2))
  refine ⟨fun S => (∏ c ∈ S, w c) * g₀ S, fun S => ?_, fun a b S hb ha => ?_⟩
  · have hp := prod_mul_self_eq_one S w hw
    linear_combination (g₀ S * g₀ S) * hp + hg₀ S
  · rw [hopAmp_padConf, hhop₀ a b S hb ha]
    have hpm := prod_hopTo_mul w hw hb ha
    linear_combination -(g₀ (hopTo a b S) * g₀ S * hopAmp (stdSign (W₁ × Fin 2)) a b S) * hpm

/-- Chosen `±1` fermionic gauge for `padConf e`. -/
def padGauge (e : W₁ ↪ W₂) : Finset (W₁ × Fin 2) → ℝ :=
  Classical.choose (exists_padGauge e)

lemma padGauge_mul_self (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) :
    padGauge e S * padGauge e S = 1 :=
  (Classical.choose_spec (exists_padGauge e)).1 S

lemma padGauge_hop (e : W₁ ↪ W₂) {a b : W₁ × Fin 2} {S : Finset (W₁ × Fin 2)}
    (hb : b ∈ S) (ha : a ∉ S) :
    hopAmp (stdSign (W₂ × Fin 2)) (padOrb e a) (padOrb e b) (padConf e S) =
      padGauge e (hopTo a b S) * padGauge e S * hopAmp (stdSign (W₁ × Fin 2)) a b S :=
  (Classical.choose_spec (exists_padGauge e)).2 a b S hb ha

/-- Rephased complex Fock-space extension filling all new sites `W₂ \ Set.range e` with one
spin-up electron. -/
def padVec (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) : Fock (W₂ × Fin 2) :=
  WithLp.toLp 2 (Function.extend (padConf e) (fun S => (padGauge e S : ℂ) * ψ S) 0)

@[simp] lemma padVec_apply (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) (S : Finset (W₁ × Fin 2)) :
    padVec e ψ (padConf e S) = (padGauge e S : ℂ) * ψ S :=
  (padConf_inj e).extend_apply (fun S => (padGauge e S : ℂ) * ψ S)
    (0 : Finset (W₂ × Fin 2) → ℂ) S

lemma padVec_out (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) {T : Finset (W₂ × Fin 2)}
    (hT : T ∉ Set.range (padConf e)) :
    padVec e ψ T = 0 :=
  Function.extend_apply' (fun S => (padGauge e S : ℂ) * ψ S)
    (0 : Finset (W₂ × Fin 2) → ℂ) T hT

lemma norm_padGauge_sq (e : W₁ ↪ W₂) (S : Finset (W₁ × Fin 2)) :
    ‖(padGauge e S : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, padGauge_mul_self]

lemma padVec_norm_sq_apply (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) (S : Finset (W₁ × Fin 2)) :
    ‖padVec e ψ (padConf e S)‖ ^ 2 = ‖ψ S‖ ^ 2 := by
  rw [padVec_apply, norm_mul, mul_pow, norm_padGauge_sq, one_mul]

lemma padVec_norm_sq (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) :
    ‖padVec e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective (padConf e) (padConf_inj e) _ _
    (fun T hT => by simp [padVec_out e ψ hT])
    (fun S => by rw [padVec_norm_sq_apply])

lemma padVec_norm (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) :
    ‖padVec e ψ‖ = ‖ψ‖ := by
  have h := padVec_norm_sq e ψ
  nlinarith [norm_nonneg ψ, norm_nonneg (padVec e ψ)]

lemma padVec_mem_electronSector (e : W₁ ↪ W₂) {n : ℕ} {ψ : Fock (W₁ × Fin 2)}
    (hψ : ψ ∈ electronSector (W₁ × Fin 2) n) :
    padVec e ψ ∈ electronSector (W₂ × Fin 2) (n + (Fintype.card W₂ - Fintype.card W₁)) := by
  intro T hT
  by_cases h : T ∈ Set.range (padConf e)
  · obtain ⟨S, rfl⟩ := h
    rw [padVec_apply]
    have hS : S.card ≠ n := fun hs => hT (by rw [card_padConf, hs])
    simp [hψ S hS]
  · exact padVec_out e ψ h

/-! ### Expectation values of double occupancy and hopping on `padVec` -/

lemma doubleOp_apply_gen {W : Type*} [Fintype W] [DecidableEq W]
    (x : W) (φ : Fock (W × Fin 2)) (T : Finset (W × Fin 2)) :
    doubleOp x φ T = if (x, (0 : Fin 2)) ∈ T ∧ (x, (1 : Fin 2)) ∈ T then φ T else 0 := by
  unfold doubleOp
  rw [Module.End.mul_apply, create_annihilate_self_apply, create_annihilate_self_apply]
  split_ifs <;> simp_all

lemma expect_doubleOp_gen {W : Type*} [Fintype W] [DecidableEq W]
    (x : W) (φ : Fock (W × Fin 2)) :
    expect (doubleOp x) φ =
      ∑ T : Finset (W × Fin 2),
        if (x, (0 : Fin 2)) ∈ T ∧ (x, (1 : Fin 2)) ∈ T then ‖φ T‖ ^ 2 else 0 := by
  rw [expect, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [doubleOp_apply_gen]
  split_ifs
  · rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  · simp

lemma expect_doubleOp_padVec_out (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2))
    {y : W₂} (hy : y ∉ Set.range e) :
    expect (doubleOp y) (padVec e ψ) = 0 := by
  rw [expect_doubleOp_gen]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T ∈ Set.range (padConf e)
  · obtain ⟨S, rfl⟩ := hT
    have h1 : (y, (1 : Fin 2)) ∉ padConf e S := by
      rw [mem_padConf_of_notMem_range e S hy]
      decide
    simp [h1]
  · simp [padVec_out e ψ hT]

lemma expect_doubleOp_padVec_in (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) (x : W₁) :
    expect (doubleOp (e x)) (padVec e ψ) = expect (doubleOp x) ψ := by
  rw [expect_doubleOp_gen, expect_doubleOp_gen]
  symm
  refine Fintype.sum_of_injective (padConf e) (padConf_inj e) _ _ (fun T hT => ?_) (fun S => ?_)
  · simp [padVec_out e ψ hT]
  · simp only [pair_mem_padConf, padVec_norm_sq_apply]

lemma sum_expect_doubleOp_padVec (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2)) :
    ∑ y : W₂, expect (doubleOp y) (padVec e ψ) = ∑ x : W₁, expect (doubleOp x) ψ := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _
    (fun y hy => expect_doubleOp_padVec_out e ψ hy)
    (fun x => (expect_doubleOp_padVec_in e ψ x).symm)

lemma inner_hop_padVec_out (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2))
    {u v : W₂} (huv : u ≠ v) (hout : u ∉ Set.range e ∨ v ∉ Set.range e) (σ : Fin 2) :
    ⟪padVec e ψ, (create (u, σ) * annihilate (v, σ)) (padVec e ψ)⟫_ℂ = 0 := by
  have hne : ((u, σ) : W₂ × Fin 2) ≠ (v, σ) := fun h => huv (Prod.mk.inj h).1
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T ∈ Set.range (padConf e)
  · obtain ⟨S, rfl⟩ := hT
    rw [create_annihilate_apply hne]
    by_cases hmem : (u, σ) ∈ padConf e S ∧ (v, σ) ∉ padConf e S
    · rw [ite_eq_left hmem]
      have hnot : hopTo (v, σ) (u, σ) (padConf e S) ∉ Set.range (padConf e) := by
        rintro ⟨S', hS'⟩
        rcases hout with hu_out | hv_out
        · have hσ : σ = 0 := (mem_padConf_of_notMem_range e S hu_out σ).mp hmem.1
          subst hσ
          have hu' : (u, (0 : Fin 2)) ∈ padConf e S' :=
            (mem_padConf_of_notMem_range e S' hu_out 0).mpr rfl
          rw [hS'] at hu'
          exact notMem_hopTo hne.symm (padConf e S) hu'
        · have hσ01 : σ = 0 ∨ σ = 1 := by fin_cases σ <;> simp
          rcases hσ01 with rfl | rfl
          · exact hmem.2 ((mem_padConf_of_notMem_range e S hv_out 0).mpr rfl)
          · have hv' : (v, (1 : Fin 2)) ∈ hopTo (v, (1 : Fin 2)) (u, (1 : Fin 2)) (padConf e S) :=
              mem_hopTo_self _ _ _
            rw [← hS', mem_padConf_of_notMem_range e S' hv_out 1] at hv'
            exact absurd hv' (by decide)
      simp [padVec_out e ψ hnot]
    · simp [hmem]
  · simp [padVec_out e ψ hT]

lemma inner_hop_padVec_in (e : W₁ ↪ W₂) (ψ : Fock (W₁ × Fin 2))
    {x y : W₁} (hxy : x ≠ y) (σ : Fin 2) :
    ⟪padVec e ψ, (create (e x, σ) * annihilate (e y, σ)) (padVec e ψ)⟫_ℂ =
      ⟪ψ, (create (x, σ) * annihilate (y, σ)) ψ⟫_ℂ := by
  have hne₁ : ((x, σ) : W₁ × Fin 2) ≠ (y, σ) := fun h => hxy (Prod.mk.inj h).1
  have hne₂ : ((e x, σ) : W₂ × Fin 2) ≠ (e y, σ) := fun h => hxy (e.injective (Prod.mk.inj h).1)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective (padConf e) (padConf_inj e) _ _ (fun T hT => ?_) (fun S => ?_)
  · simp [padVec_out e ψ hT]
  · rw [create_annihilate_apply hne₁, create_annihilate_apply hne₂]
    simp only [pair_mem_padConf]
    by_cases hmem : (x, σ) ∈ S ∧ (y, σ) ∉ S
    · rw [ite_eq_left hmem, ite_eq_left hmem]
      change _ = ⟪padVec e ψ (padConf e S),
        (hopAmp (stdSign (W₂ × Fin 2)) (padOrb e (y, σ)) (padOrb e (x, σ)) (padConf e S) : ℂ) *
          padVec e ψ (hopTo (padOrb e (y, σ)) (padOrb e (x, σ)) (padConf e S))⟫_ℂ
      rw [hopTo_padConf, padVec_apply, padVec_apply, padGauge_hop e hmem.1 hmem.2]
      have hgH : (padGauge e (hopTo (y, σ) (x, σ) S) : ℂ) *
          (padGauge e (hopTo (y, σ) (x, σ) S) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, padGauge_mul_self, Complex.ofReal_one]
      have hrew :
          ((padGauge e (hopTo (y, σ) (x, σ) S) * padGauge e S *
              hopAmp (stdSign (W₁ × Fin 2)) (y, σ) (x, σ) S : ℝ) : ℂ) *
            ((padGauge e (hopTo (y, σ) (x, σ) S) : ℂ) * ψ (hopTo (y, σ) (x, σ) S)) =
          (padGauge e S : ℂ) *
            ((hopAmp (stdSign (W₁ × Fin 2)) (y, σ) (x, σ) S : ℂ) *
              ψ (hopTo (y, σ) (x, σ) S)) := by
        push_cast
        linear_combination ((padGauge e S : ℂ) *
          (hopAmp (stdSign (W₁ × Fin 2)) (y, σ) (x, σ) S : ℂ) *
          ψ (hopTo (y, σ) (x, σ) S)) * hgH
      rw [hrew]
      have hgS : (padGauge e S : ℂ) * (padGauge e S : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, padGauge_mul_self, Complex.ofReal_one]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      linear_combination -((hopAmp (stdSign (W₁ × Fin 2)) (y, σ) (x, σ) S : ℂ) *
        ψ (hopTo (y, σ) (x, σ) S) * conj (ψ S)) * hgS
    · simp [hmem]

lemma expect_hoppingOp_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (φ : Fock (W × Fin 2)) :
    expect (hoppingOp G) φ =
      -∑ x : W, ∑ y : W, if G.Adj x y then
        ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) φ else 0 := by
  unfold expect hoppingOp
  simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, LinearMap.sum_apply,
    inner_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  · simp

lemma expect_hubbardModelOp_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (U : ℝ) (φ : Fock (W × Fin 2)) :
    expect (hubbardModelOp G U) φ =
      expect (hoppingOp G) φ + U * ∑ x : W, expect (doubleOp x) φ := by
  unfold expect hubbardModelOp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_add_right, inner_smul_right, inner_sum, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_sum]

lemma expect_hoppingOp_padVec (e : W₁ ↪ W₂) (H : SimpleGraph W₂) [DecidableRel H.Adj]
    (K : SimpleGraph W₁) [DecidableRel K.Adj] (hK : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y))
    (ψ : Fock (W₁ × Fin 2)) :
    expect (hoppingOp H) (padVec e ψ) = expect (hoppingOp K) ψ := by
  rw [expect_hoppingOp_eq, expect_hoppingOp_eq]
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun u hu => ?_) (fun x => ?_)
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with huv
    · refine Finset.sum_eq_zero fun σ _ => ?_
      unfold expect
      rw [inner_hop_padVec_out e ψ (H.ne_of_adj huv) (Or.inl hu) σ, Complex.zero_re]
    · rfl
  · refine Fintype.sum_of_injective e e.injective _ _ (fun v hv => ?_) (fun y => ?_)
    · split_ifs with huv
      · refine Finset.sum_eq_zero fun σ _ => ?_
        unfold expect
        rw [inner_hop_padVec_out e ψ (H.ne_of_adj huv) (Or.inr hv) σ, Complex.zero_re]
      · rfl
    · by_cases hxy : K.Adj x y
      · have hH : H.Adj (e x) (e y) := (hK x y).mp hxy
        rw [ite_eq_left hxy, ite_eq_left hH]
        refine Finset.sum_congr rfl fun σ _ => ?_
        unfold expect
        rw [inner_hop_padVec_in e ψ (K.ne_of_adj hxy) σ]
      · have hH : ¬H.Adj (e x) (e y) := fun h => hxy ((hK x y).mpr h)
        rw [ite_eq_right hxy, ite_eq_right hH]

/-- Exact Fock-space energy identity for the single-spin-up occupied extension:
all cross-boundary and exterior hopping terms vanish identically, and new sites carry zero
double occupancy. -/
theorem expect_hubbardModelOp_padVec (e : W₁ ↪ W₂) (H : SimpleGraph W₂) [DecidableRel H.Adj]
    (K : SimpleGraph W₁) [DecidableRel K.Adj] (hK : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y))
    (U : ℝ) (ψ : Fock (W₁ × Fin 2)) :
    expect (hubbardModelOp H U) (padVec e ψ) = expect (hubbardModelOp K U) ψ := by
  rw [expect_hubbardModelOp_eq, expect_hubbardModelOp_eq,
    expect_hoppingOp_padVec e H K hK ψ, sum_expect_doubleOp_padVec e ψ]

end FockExtension

/-! ### Bond deletion on complex Fock vectors -/

section BondDeletion

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma norm_sq_create_annihilate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (ψ : Fock ι) :
    ‖(create a * annihilate b) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let A : Finset (Finset ι) := Finset.univ.filter fun S => a ∈ S ∧ b ∉ S
  have h1 : (∑ S : Finset ι, ‖(create a * annihilate b) ψ S‖ ^ 2) =
      ∑ S ∈ A, ‖ψ (hopTo b a S)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [create_annihilate_apply hab]
    split_ifs with h
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_hopAmp_eq_one, one_pow, one_mul]
    · simp
  have hinj : Set.InjOn (hopTo b a) (A : Set (Finset ι)) := by
    intro S₁ h₁ S₂ h₂ heq
    have hm₁ := (Finset.mem_filter.mp h₁).2
    have hm₂ := (Finset.mem_filter.mp h₂).2
    have hrev := congrArg (hopTo a b) heq
    rwa [hopTo_hopTo hm₁.1 hm₁.2, hopTo_hopTo hm₂.1 hm₂.2] at hrev
  have himg : ∑ T ∈ A.image (hopTo b a), ‖ψ T‖ ^ 2 = ∑ S ∈ A, ‖ψ (hopTo b a S)‖ ^ 2 :=
    Finset.sum_image (f := fun T => ‖ψ T‖ ^ 2) hinj
  rw [h1, ← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma abs_expect_create_annihilate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (ψ : Fock ι) :
    |expect (create a * annihilate b) ψ| ≤ ‖ψ‖ ^ 2 := by
  have hnorm : ‖(create a * annihilate b) ψ‖ ≤ ‖ψ‖ := by
    have hsq := norm_sq_create_annihilate_le hab ψ
    nlinarith [norm_nonneg ((create a * annihilate b) ψ), norm_nonneg ψ]
  calc |expect (create a * annihilate b) ψ|
      = |(⟪ψ, (create a * annihilate b) ψ⟫_ℂ).re| := rfl
    _ ≤ ‖⟪ψ, (create a * annihilate b) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖(create a * annihilate b) ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖ψ‖ ^ 2 := (sq ‖ψ‖).symm

/-- Deleting directed edges from `G` to obtain `K` changes `expect (hubbardModelOp · U) ψ`
by at most `2 * (# deleted directed edges) * ‖ψ‖^2`. -/
theorem abs_expect_hubbardModelOp_sub_le (K G : SimpleGraph W) [DecidableRel K.Adj]
    [DecidableRel G.Adj] (hsub : ∀ x y, K.Adj x y → G.Adj x y) (U : ℝ) (ψ : Fock (W × Fin 2)) :
    |expect (hubbardModelOp K U) ψ - expect (hubbardModelOp G U) ψ| ≤
      2 * (∑ x : W, ∑ y : W, if G.Adj x y ∧ ¬K.Adj x y then (1 : ℝ) else 0) * ‖ψ‖ ^ 2 := by
  have hdiff : expect (hubbardModelOp K U) ψ - expect (hubbardModelOp G U) ψ =
      ∑ x : W, ∑ y : W, if G.Adj x y ∧ ¬K.Adj x y then
        ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0 := by
    rw [expect_hubbardModelOp_eq, expect_hubbardModelOp_eq,
      expect_hoppingOp_eq, expect_hoppingOp_eq]
    have hsum : (∑ x : W, ∑ y : W, if G.Adj x y then
          ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0) -
        (∑ x : W, ∑ y : W, if K.Adj x y then
          ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0) =
        ∑ x : W, ∑ y : W, if G.Adj x y ∧ ¬K.Adj x y then
          ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hK : K.Adj x y
      · simp [hK, hsub x y hK]
      · by_cases hG : G.Adj x y <;> simp [hK, hG]
    linarith
  rw [hdiff]
  calc |∑ x : W, ∑ y : W, if G.Adj x y ∧ ¬K.Adj x y then
          ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0|
      ≤ ∑ x : W, ∑ y : W, |if G.Adj x y ∧ ¬K.Adj x y then
          ∑ σ : Fin 2, expect (create (x, σ) * annihilate (y, σ)) ψ else 0| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : W, ∑ y : W,
          if G.Adj x y ∧ ¬K.Adj x y then 2 * ‖ψ‖ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · have hne : ∀ σ : Fin 2, ((x, σ) : W × Fin 2) ≠ (y, σ) :=
            fun _ he => G.ne_of_adj h.1 (Prod.mk.inj he).1
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Fin.sum_univ_two]
          have h0 := abs_expect_create_annihilate_le (hne 0) ψ
          have h1 := abs_expect_create_annihilate_le (hne 1) ψ
          linarith
        · simp
    _ = 2 * (∑ x : W, ∑ y : W, if G.Adj x y ∧ ¬K.Adj x y then (1 : ℝ) else 0) * ‖ψ‖ ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring

end BondDeletion

/-! ### Surface polynomial bounds and interior `middle` cube comparison -/

lemma pow_sub_pow_le_dim (d : Dim) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    a ^ d.toNat - b ^ d.toNat ≤ (d.toNat : ℝ) * (a - b) * a ^ (d.toNat - 1) := by
  cases d with
  | d2 =>
    change a ^ 2 - b ^ 2 ≤ (2 : ℝ) * (a - b) * a ^ 1
    nlinarith [sq_nonneg (a - b)]
  | d3 =>
    change a ^ 3 - b ^ 3 ≤ (3 : ℝ) * (a - b) * a ^ 2
    have hnn : 0 ≤ (a - b) ^ 2 * (2 * a + b) :=
      mul_nonneg (sq_nonneg (a - b)) (by linarith)
    linarith

lemma loss_le_poly (d : Dim) (L N : ℕ) :
    WeakExchange.Pad.loss d L N ≤
      (d.toNat : ℝ) * ((N : ℝ) + 2) * (L : ℝ) ^ (d.toNat - 1) := by
  unfold WeakExchange.Pad.loss torusSites
  push_cast
  have hb0 : (0 : ℝ) ≤ ((L - (N + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hba : ((L - (N + 2) : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L (N + 2))
  have hdiff : (L : ℝ) - ((L - (N + 2) : ℕ) : ℝ) ≤ (N : ℝ) + 2 := by
    have hnat : L ≤ (L - (N + 2)) + (N + 2) := by omega
    have hcast : (L : ℝ) ≤ (((L - (N + 2)) + (N + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  refine (pow_sub_pow_le_dim d hb0 hba).trans ?_
  have hpow : (0 : ℝ) ≤ (L : ℝ) ^ (d.toNat - 1) := by positivity
  have hd0 : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hd0) hpow]

lemma loss_zero_le (d : Dim) (L : ℕ) :
    WeakExchange.Pad.loss d L 0 ≤ (2 * (d.toNat : ℝ)) * (L : ℝ) ^ (d.toNat - 1) := by
  have h := loss_le_poly d L 0
  simpa [mul_comm, mul_left_comm] using h

lemma loss_pos_le (d : Dim) (L : ℕ) {q : ℕ} (hq : 0 < q) :
    WeakExchange.Pad.loss d L q ≤
      (3 * (d.toNat : ℝ)) * (q : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
  have h1 := loss_le_poly d L q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (q : ℝ) + 2 ≤ 3 * (q : ℝ) := by linarith
  have hpow : (0 : ℝ) ≤ (L : ℝ) ^ (d.toNat - 1) := by positivity
  have hd0 : (0 : ℝ) ≤ (d.toNat : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hd0) hpow
  refine h1.trans ?_
  linarith

section TorusCubes

variable {d : Dim} {L M q : ℕ} [NeZero L] [NeZero M]

lemma place_map_cube (hLM : L < M) (hqL : q ≤ L) {z : V d L}
    (hz : z ∈ WeakExchange.Pad.core d L q) :
    (cube q z).map (WeakExchange.Pad.place d hLM) =
      cube q (WeakExchange.Pad.place d hLM z) := by
  let e := WeakExchange.Pad.place d hLM
  have hsub : (cube q z).map e ⊆ cube q (e z) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (WeakExchange.Pad.place_cube hLM hz x).mpr hx
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_map, cube_card q hqL z, cube_card q (hqL.trans hLM.le) (e z)]

lemma missing_padConf_place (hLM : L < M) (hqL : q ≤ L) {z : V d L}
    (hz : z ∈ WeakExchange.Pad.core d L q) (S : Finset (V d L × Fin 2)) :
    missing (d := d) (cube q (WeakExchange.Pad.place d hLM z))
      (padConf (WeakExchange.Pad.place d hLM) S) =
    missing (d := d) (cube q z) S := by
  let e := WeakExchange.Pad.place d hLM
  have hcube : cube q (e z) = (cube q z).map e := (place_map_cube hLM hqL hz).symm
  have hfilt : (padConf e S).filter (fun p => p.1 ∈ (cube q z).map e) =
      (S.filter (fun p => p.1 ∈ cube q z)).map (padOrb e) := by
    ext ⟨y, σ⟩
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hmem, x, hx, rfl⟩
      rw [pair_mem_padConf] at hmem
      exact ⟨(x, σ), ⟨hmem, hx⟩, rfl⟩
    · rintro ⟨⟨x, τ⟩, ⟨hS, hx⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [pair_mem_padConf]
      exact ⟨hS, x, hx, rfl⟩
  unfold missing
  rw [hcube, hfilt, Finset.card_map, Finset.card_map]

lemma sum_middle_pureOp_eq {K : ℕ} [NeZero K] (φ : Vec d K) (ν ε ℓ : ℝ) (q : ℕ) :
    (∑ z : V d K, middle (d := d) (pureOp φ) ν ε ℓ q z) =
      let a := rhoStarConst d * ℓ ^ d.toNat
      ∑ S : Finset (V d K × Fin 2), ‖φ S‖ ^ 2 *
        ((Finset.univ.filter fun z : V d K =>
          missing (d := d) (cube q z) S ∈ Set.Icc (ε * a) ((1 - ν) * a)).card : ℝ) := by
  classical
  unfold middle
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [pure_prob]
  calc (∑ z : V d K,
          if missing (d := d) (cube q z) S ∈
              Set.Icc (ε * (rhoStarConst d * ℓ ^ d.toNat))
                ((1 - ν) * (rhoStarConst d * ℓ ^ d.toNat))
          then ‖φ S‖ ^ 2 else 0)
      = ∑ z : V d K, ‖φ S‖ ^ 2 *
          if missing (d := d) (cube q z) S ∈
              Set.Icc (ε * (rhoStarConst d * ℓ ^ d.toNat))
                ((1 - ν) * (rhoStarConst d * ℓ ^ d.toNat))
          then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact `loss d L q` upper bound comparing the total `middle` weight of `ψ` on `L` with
that of `padVec (place d hLM) ψ` on `M`. -/
theorem sum_middle_padVec_le (hLM : L < M) (hqL : q ≤ L) (ψ : Vec d L) (ν ε ℓ : ℝ) :
    (∑ z : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q z) ≤
      (∑ w : V d M, middle (d := d) (pureOp (padVec (WeakExchange.Pad.place d hLM) ψ)) ν ε ℓ q w) +
        WeakExchange.Pad.loss d L q * ‖ψ‖ ^ 2 := by
  classical
  let e := WeakExchange.Pad.place d hLM
  let a := rhoStarConst d * ℓ ^ d.toNat
  let I := Set.Icc (ε * a) ((1 - ν) * a)
  rw [sum_middle_pureOp_eq ψ ν ε ℓ q, sum_middle_pureOp_eq (padVec e ψ) ν ε ℓ q]
  dsimp only
  have hrhs : (∑ T : Finset (V d M × Fin 2), ‖padVec e ψ T‖ ^ 2 *
        ((Finset.univ.filter fun w : V d M =>
          missing (d := d) (cube q w) T ∈ I).card : ℝ)) =
      ∑ S : Finset (V d L × Fin 2), ‖ψ S‖ ^ 2 *
        ((Finset.univ.filter fun w : V d M =>
          missing (d := d) (cube q w) (padConf e S) ∈ I).card : ℝ) := by
    symm
    refine Fintype.sum_of_injective (padConf e) (padConf_inj e) _ _
      (fun T hT => by simp [padVec_out e ψ hT])
      (fun S => by rw [padVec_norm_sq_apply])
  change (∑ S : Finset (V d L × Fin 2), ‖ψ S‖ ^ 2 *
      ((Finset.univ.filter fun z : V d L =>
        missing (d := d) (cube q z) S ∈ I).card : ℝ)) ≤
    (∑ T : Finset (V d M × Fin 2), ‖padVec e ψ T‖ ^ 2 *
      ((Finset.univ.filter fun w : V d M =>
        missing (d := d) (cube q w) T ∈ I).card : ℝ)) +
      WeakExchange.Pad.loss d L q * ‖ψ‖ ^ 2
  rw [hrhs]
  have hcard_le : ∀ S : Finset (V d L × Fin 2),
      ((Finset.univ.filter fun z : V d L =>
          missing (d := d) (cube q z) S ∈ I).card : ℝ) ≤
        ((Finset.univ.filter fun w : V d M =>
          missing (d := d) (cube q w) (padConf e S) ∈ I).card : ℝ) +
        WeakExchange.Pad.loss d L q := by
    intro S
    let A := Finset.univ.filter fun z : V d L => missing (d := d) (cube q z) S ∈ I
    let B := Finset.univ.filter fun w : V d M => missing (d := d) (cube q w) (padConf e S) ∈ I
    let C := WeakExchange.Pad.core d L q
    have hsub : (A ∩ C).map e ⊆ B := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨hzA, hzC⟩ := Finset.mem_inter.mp hz
      have hzI : missing (d := d) (cube q z) S ∈ I := (Finset.mem_filter.mp hzA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [missing_padConf_place hLM hqL hzC S]
    have hmap_le : (A ∩ C).card ≤ B.card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_map] at hc
    have hsplit : A ⊆ (A ∩ C) ∪ Cᶜ := by
      intro z hz
      by_cases hzC : z ∈ C <;> simp [hz, hzC]
    have hnat : A.card ≤ B.card + Cᶜ.card :=
      (Finset.card_le_card hsplit).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hmap_le _))
    rw [← WeakExchange.Pad.core_loss d L q]
    exact_mod_cast hnat
  calc (∑ S : Finset (V d L × Fin 2), ‖ψ S‖ ^ 2 *
          ((Finset.univ.filter fun z : V d L =>
            missing (d := d) (cube q z) S ∈ I).card : ℝ))
      ≤ ∑ S : Finset (V d L × Fin 2), ‖ψ S‖ ^ 2 *
          (((Finset.univ.filter fun w : V d M =>
            missing (d := d) (cube q w) (padConf e S) ∈ I).card : ℝ) +
            WeakExchange.Pad.loss d L q) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hcard_le S) (sq_nonneg _)
    _ = (∑ S : Finset (V d L × Fin 2), ‖ψ S‖ ^ 2 *
          ((Finset.univ.filter fun w : V d M =>
            missing (d := d) (cube q w) (padConf e S) ∈ I).card : ℝ)) +
        WeakExchange.Pad.loss d L q * ‖ψ‖ ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← EuclideanSpace.norm_sq_eq]
        ring

end TorusCubes

end HPad

/-! ## Main finite-volume Hubbard padding theorems -/

/-- Explicit dimension-only surface constant `C_d = 8 d^2` (`32` in 2D, `72` in 3D)
controlling both the cut-bond hopping cost and the boundary-origin `middle` loss. -/
def padConst (d : Dim) : ℝ := 8 * (d.toNat : ℝ) ^ 2

lemma padConst_pos (d : Dim) : 0 < padConst d := by
  cases d <;> norm_num [padConst, Dim.toNat]

/-- Uniform Hubbard padding construction on `(ℤ / Lℤ)^d ↪ (ℤ / Mℤ)^d` for `L < M`:
a single extended unit vector `χ ∈ sectorH d M h` simultaneously satisfies the cut-bond
energy inequality for all `U : ℝ` and the cube-sum `middle` comparison for all `0 < q ≤ L`
and all parameters `ν ε ℓ : ℝ`. -/
theorem hubbard_pad_general (d : Dim) {L M h : ℕ} [NeZero L] [NeZero M]
    (hLM : L < M) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (h1 : ‖ψ‖ = 1) :
    ∃ χ : Vec d M, χ ∈ sectorH d M h ∧ ‖χ‖ = 1 ∧
      (∀ U : ℝ,
        expect (hubbardModelOp (torusGraph d.toNat M) U) χ ≤
          expect (hubbardModelOp (torusGraph d.toNat L) U) ψ +
            padConst d * (L : ℝ) ^ (d.toNat - 1)) ∧
      (∀ {q : ℕ}, 0 < q → q ≤ L → ∀ ν ε ℓ : ℝ,
        (∑ z : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q z) ≤
          (∑ w : V d M, middle (d := d) (pureOp χ) ν ε ℓ q w) +
            padConst d * (q : ℝ) * (L : ℝ) ^ (d.toNat - 1)) := by
  let e : V d L ↪ V d M := WeakExchange.Pad.place d hLM
  let χ : Vec d M := HPad.padVec e ψ
  have hcardL : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  have hcardM : Fintype.card (V d M) = torusSites d M := card_site d.toNat M
  have hsites_le : torusSites d L ≤ torusSites d M :=
    Nat.pow_le_pow_left hLM.le d.toNat
  have hsec : χ ∈ sectorH d M h := by
    have hm := HPad.padVec_mem_electronSector e hψ
    rw [hcardL, hcardM, show (torusSites d L - h) + (torusSites d M - torusSites d L) =
      torusSites d M - h by omega] at hm
    exact hm
  have hnorm : ‖χ‖ = 1 := (HPad.padVec_norm e ψ).trans h1
  refine ⟨χ, hsec, hnorm, ?_, ?_⟩
  · intro U
    let H := torusGraph d.toNat M
    let G := torusGraph d.toNat L
    let K : SimpleGraph (V d L) := H.comap e
    have hK : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y) := fun _ _ => Iff.rfl
    let _ : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
    rw [HPad.expect_hubbardModelOp_padVec e H K hK U ψ]
    have hdel := (abs_le.mp (HPad.abs_expect_hubbardModelOp_sub_le K G
      (fun _ _ => WeakExchange.Pad.induced_sub hLM) U ψ)).2
    rw [h1, one_pow, mul_one] at hdel
    have hlost := WeakExchange.Pad.lost_bonds hLM 0 K hK
    have hloss0 := HPad.loss_zero_le d L
    have hd0 : (0 : ℝ) ≤ ((2 * d.toNat : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (2 : ℝ) * (∑ x : V d L, ∑ y : V d L, if G.Adj x y ∧ ¬K.Adj x y then (1 : ℝ) else 0) ≤
        padConst d * (L : ℝ) ^ (d.toNat - 1) := by
      calc (2 : ℝ) * (∑ x : V d L, ∑ y : V d L, if G.Adj x y ∧ ¬K.Adj x y then (1 : ℝ) else 0)
          ≤ 2 * (WeakExchange.Pad.loss d L 0 * ((2 * d.toNat : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlost (by norm_num)
        _ ≤ 2 * (((2 * (d.toNat : ℝ)) * (L : ℝ) ^ (d.toNat - 1)) * ((2 * d.toNat : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hloss0 hd0) (by norm_num)
        _ = padConst d * (L : ℝ) ^ (d.toNat - 1) := by
            unfold padConst
            push_cast
            ring
    linarith
  · intro q hq0 hqL ν ε ℓ
    have hmid := HPad.sum_middle_padVec_le hLM hqL ψ ν ε ℓ
    rw [h1, one_pow, mul_one] at hmid
    have hlossq := HPad.loss_pos_le d L hq0
    have h3le8 : 3 * (d.toNat : ℝ) ≤ padConst d := by
      cases d <;> norm_num [padConst, Dim.toNat]
    have hqpow : (0 : ℝ) ≤ (q : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by positivity
    have hpad : (3 * (d.toNat : ℝ)) * (q : ℝ) * (L : ℝ) ^ (d.toNat - 1) ≤
        padConst d * (q : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      have hm := mul_le_mul_of_nonneg_right h3le8 hqpow
      linarith
    linarith [hmid, hlossq, hpad]

/-- Target Section 5 finite Hubbard padding inequality in the full complex Fock space. -/
theorem hubbard_pad (d : Dim) {U : ℝ} (_hU : 0 < U) {L M q h : ℕ} [NeZero L] [NeZero M]
    (_hL : IsEvenTorusSize L) (_hM : IsEvenTorusSize M) (hLM : L + 2 ≤ M)
    (hq0 : 0 < q) (hqL : q ≤ L) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (h1 : ‖ψ‖ = 1) :
    ∃ χ : Vec d M, χ ∈ sectorH d M h ∧ ‖χ‖ = 1 ∧
      expect (hubbardModelOp (torusGraph d.toNat M) U) χ ≤
        expect (hubbardModelOp (torusGraph d.toNat L) U) ψ +
          padConst d * (L : ℝ) ^ (d.toNat - 1) ∧
      (∀ ν ε ℓ : ℝ,
        (∑ z : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q z) ≤
          (∑ w : V d M, middle (d := d) (pureOp χ) ν ε ℓ q w) +
            padConst d * (q : ℝ) * (L : ℝ) ^ (d.toNat - 1)) := by
  have hlt : L < M := by omega
  obtain ⟨χ, hsec, hnorm, henergy, hmid⟩ := hubbard_pad_general d hlt hh hψ h1
  exact ⟨χ, hsec, hnorm, henergy U, fun ν ε ℓ => hmid hq0 hqL ν ε ℓ⟩

end FixedU
