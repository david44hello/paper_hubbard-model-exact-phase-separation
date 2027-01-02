-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPacking
public import FixedU.ZPackBounds
public import WeakExchange.TileBox
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro WeakExchange
open scoped BigOperators InnerProductSpace

/-! # Fermionic Fock product states, tile embeddings, and two-population packing for `rawZ` -/

section FockProduct

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Vector supported on occupation sets whose occupied sites all lie in `B`. -/
def SuppSites (B : Finset W) (ψ : Fock (W × Fin 2)) : Prop :=
  ∀ X : Finset (W × Fin 2), ψ X ≠ 0 → ∀ p ∈ X, p.1 ∈ B

/-- Vector supported on occupation sets having exact electron count `n` inside `D`. -/
def FixedCountIn (D : Finset W) (n : ℕ) (ψ : Fock (W × Fin 2)) : Prop :=
  ∀ X : Finset (W × Fin 2), ψ X ≠ 0 → (X.filter fun p => p.1 ∈ D).card = n

def partIn (B : Finset W) (X : Finset (W × Fin 2)) : Finset (W × Fin 2) :=
  X.filter fun p => p.1 ∈ B

def partOut (B : Finset W) (X : Finset (W × Fin 2)) : Finset (W × Fin 2) :=
  X.filter fun p => p.1 ∉ B

omit [Fintype W] in
lemma partIn_union_partOut (B : Finset W) (X : Finset (W × Fin 2)) :
    partIn B X ∪ partOut B X = X := by
  ext p; simp [partIn, partOut]; tauto

omit [Fintype W] in
lemma disjoint_partIn_partOut (B : Finset W) (X : Finset (W × Fin 2)) :
    Disjoint (partIn B X) (partOut B X) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

omit [Fintype W] in
lemma card_partIn_add_partOut (B : Finset W) (X : Finset (W × Fin 2)) :
    (partIn B X).card + (partOut B X).card = X.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_partIn_partOut B X), partIn_union_partOut]

omit [Fintype W] in
lemma partIn_of_union {B : Finset W} {Y₁ Y₂ : Finset (W × Fin 2)}
    (h1 : ∀ p ∈ Y₁, p.1 ∈ B) (h2 : ∀ p ∈ Y₂, p.1 ∉ B) :
    partIn B (Y₁ ∪ Y₂) = Y₁ := by
  ext p
  simp only [partIn, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hp, hB⟩
    · exact hp
    · exact absurd hB (h2 p hp)
  · intro hp; exact ⟨Or.inl hp, h1 p hp⟩

omit [Fintype W] in
lemma partOut_of_union {B : Finset W} {Y₁ Y₂ : Finset (W × Fin 2)}
    (h1 : ∀ p ∈ Y₁, p.1 ∈ B) (h2 : ∀ p ∈ Y₂, p.1 ∉ B) :
    partOut B (Y₁ ∪ Y₂) = Y₂ := by
  ext p
  simp only [partOut, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hp, hB⟩
    · exact absurd (h1 p hp) hB
    · exact hp
  · intro hp; exact ⟨Or.inr hp, h2 p hp⟩

omit [Fintype W] in
lemma noDouble_iff_parts (B : Finset W) (X : Finset (W × Fin 2)) :
    NoDouble X ↔ NoDouble (partIn B X) ∧ NoDouble (partOut B X) := by
  constructor
  · intro h
    refine ⟨fun x hx => h x ⟨(Finset.mem_filter.mp hx.1).1, (Finset.mem_filter.mp hx.2).1⟩,
      fun x hx => h x ⟨(Finset.mem_filter.mp hx.1).1, (Finset.mem_filter.mp hx.2).1⟩⟩
  · rintro ⟨h1, h2⟩ x ⟨hx0, hx1⟩
    by_cases hxB : x ∈ B
    · exact h1 x ⟨Finset.mem_filter.mpr ⟨hx0, hxB⟩, Finset.mem_filter.mpr ⟨hx1, hxB⟩⟩
    · exact h2 x ⟨Finset.mem_filter.mpr ⟨hx0, hxB⟩, Finset.mem_filter.mpr ⟨hx1, hxB⟩⟩

omit [DecidableEq W] in
lemma SuppSites.mono {B₁ B₂ : Finset W} (hsub : B₁ ⊆ B₂) {ψ : Fock (W × Fin 2)}
    (hψ : SuppSites B₁ ψ) : SuppSites B₂ ψ :=
  fun X hX p hp => hsub (hψ X hX p hp)

lemma SuppSites.to_compl {B₁ B : Finset W} (hd : Disjoint B₁ B) {ψ : Fock (W × Fin 2)}
    (hψ : SuppSites B₁ ψ) : SuppSites Bᶜ ψ :=
  fun X hX p hp => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd (hψ X hX p hp))

lemma SuppSites.projectionOp {B : Finset W} {ψ : Fock (W × Fin 2)}
    (hψ : SuppSites B ψ) : SuppSites B (projectionOp W ψ) := by
  intro X hX
  have hne : ψ X ≠ 0 := by
    intro h0
    apply hX
    change (if NoDouble X then ψ X else 0) = 0
    simp [h0]
  exact hψ X hne

lemma LocalOn.preserves_suppSites {S B : Finset W} (hSB : S ⊆ B)
    {A : Module.End ℂ (Fock (W × Fin 2))} (hA : LocalOn S A)
    {ψ : Fock (W × Fin 2)} (hψ : SuppSites B ψ) : SuppSites B (A ψ) := by
  induction hA generalizing ψ with
  | zero => intro X hX; simp at hX
  | one => exact hψ
  | @gen a b ha hb =>
    intro X hX
    by_cases hab : a = b
    · subst hab
      rw [create_annihilate_self_apply] at hX
      have hne : ψ X ≠ 0 := fun h0 => by simp [h0] at hX
      exact hψ X hne
    · rw [create_annihilate_apply hab] at hX
      by_cases hc : a ∈ X ∧ b ∉ X
      · rw [ite_eq_left hc] at hX
        have hne : ψ (hopTo b a X) ≠ 0 := fun h0 => by simp [h0] at hX
        intro p hp
        by_cases hpa : p = a
        · subst hpa; exact hSB ha
        · exact hψ (hopTo b a X) hne p
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpa, hp⟩))
      · simp [hc] at hX
  | @add A₁ A₂ _ _ ih1 ih2 =>
    intro X hX
    by_cases h1 : A₁ ψ X = 0
    · have h2 : A₂ ψ X ≠ 0 := fun h2 => hX (by simp [h1, h2])
      exact ih2 hψ X h2
    · exact ih1 hψ X h1
  | @sub A₁ A₂ _ _ ih1 ih2 =>
    intro X hX
    by_cases h1 : A₁ ψ X = 0
    · have h2 : A₂ ψ X ≠ 0 := fun h2 => hX (by simp [h1, h2])
      exact ih2 hψ X h2
    · exact ih1 hψ X h1
  | neg _ ih =>
    intro X hX
    rw [LinearMap.neg_apply, PiLp.neg_apply, neg_ne_zero] at hX
    exact ih hψ X hX
  | smul c _ ih =>
    intro X hX
    rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul] at hX
    exact ih hψ X (right_ne_zero_of_mul hX)
  | mul _ _ ih1 ih2 =>
    exact ih1 (ih2 hψ)

/-- Sign rule ordering all orbitals over `B` before all orbitals outside `B`. -/
def splitSign (B : Finset W) (s : SignRule (W × Fin 2)) : SignRule (W × Fin 2) where
  sgn k i :=
    if k.1 ∈ B ∧ i.1 ∈ B then s.sgn k i
    else if k.1 ∉ B ∧ i.1 ∉ B then s.sgn k i
    else if k.1 ∈ B then -1
    else 1
  sq_one k i := by
    split_ifs
    · exact s.sq_one k i
    · exact s.sq_one k i
    · norm_num
    · norm_num
  anti k i h := by
    by_cases hk : k.1 ∈ B <;> by_cases hi : i.1 ∈ B
    · simp [hk, hi, s.anti k i h]
    · simp [hk, hi]
    · simp [hk, hi]
    · simp [hk, hi, s.anti k i h]

omit [Fintype W] in
lemma hopAmp_splitSign_left (B : Finset W) (s : SignRule (W × Fin 2))
    {a b : W × Fin 2} (ha : a.1 ∈ B) (hb : b.1 ∈ B) (X : Finset (W × Fin 2)) :
    hopAmp (splitSign B s) b a X = hopAmp s b a (partIn B X) := by
  have hun : X.erase a = (partIn B X).erase a ∪ partOut B X := by
    ext p
    by_cases hpa : p = a
    · subst hpa; simp [partOut, ha]
    · simp [partIn, partOut, hpa]; tauto
  have hdisj : Disjoint ((partIn B X).erase a) (partOut B X) :=
    (disjoint_partIn_partOut B X).mono_left (Finset.erase_subset _ _)
  unfold hopAmp
  rw [hun, Finset.prod_union hdisj]
  have h1 : ∏ k ∈ (partIn B X).erase a, (splitSign B s).sgn k b * (splitSign B s).sgn k a =
      ∏ k ∈ (partIn B X).erase a, s.sgn k b * s.sgn k a := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkB : k.1 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
    simp [splitSign, hkB, ha, hb]
  have h2 : ∏ k ∈ partOut B X, (splitSign B s).sgn k b * (splitSign B s).sgn k a = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkB : k.1 ∉ B := (Finset.mem_filter.mp hk).2
    simp [splitSign, hkB, ha, hb]
  rw [h1, h2, mul_one]

omit [Fintype W] in
lemma hopAmp_splitSign_right (B : Finset W) (s : SignRule (W × Fin 2))
    {a b : W × Fin 2} (ha : a.1 ∉ B) (hb : b.1 ∉ B) (X : Finset (W × Fin 2)) :
    hopAmp (splitSign B s) b a X = hopAmp s b a (partOut B X) := by
  have hun : X.erase a = partIn B X ∪ (partOut B X).erase a := by
    ext p
    by_cases hpa : p = a
    · subst hpa; simp [partIn, ha]
    · simp [partIn, partOut, hpa]; tauto
  have hdisj : Disjoint (partIn B X) ((partOut B X).erase a) :=
    (disjoint_partIn_partOut B X).mono_right (Finset.erase_subset _ _)
  unfold hopAmp
  rw [hun, Finset.prod_union hdisj]
  have h1 : ∏ k ∈ partIn B X, (splitSign B s).sgn k b * (splitSign B s).sgn k a = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkB : k.1 ∈ B := (Finset.mem_filter.mp hk).2
    simp [splitSign, hkB, ha, hb]
  have h2 : ∏ k ∈ (partOut B X).erase a, (splitSign B s).sgn k b * (splitSign B s).sgn k a =
      ∏ k ∈ (partOut B X).erase a, s.sgn k b * s.sgn k a := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkB : k.1 ∉ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
    simp [splitSign, hkB, ha, hb]
  rw [h1, h2, one_mul]

/-- Diagonal gauge converting `splitSign B (stdSign _)` to `stdSign _`. -/
def hopGaugeSplit (B : Finset W) : Finset (W × Fin 2) → ℝ :=
  Classical.choose (exists_hopGauge (splitSign B (stdSign (W × Fin 2))) (stdSign (W × Fin 2)))

lemma hopGaugeSplit_sq (B : Finset W) (X : Finset (W × Fin 2)) :
    hopGaugeSplit B X * hopGaugeSplit B X = 1 :=
  (Classical.choose_spec
    (exists_hopGauge (splitSign B (stdSign (W × Fin 2))) (stdSign (W × Fin 2)))).1 X

lemma hopGaugeSplit_hop (B : Finset W) {a b : W × Fin 2} {X : Finset (W × Fin 2)}
    (hb : b ∈ X) (ha : a ∉ X) :
    hopAmp (stdSign (W × Fin 2)) a b X =
      hopGaugeSplit B (hopTo a b X) * hopGaugeSplit B X *
        hopAmp (splitSign B (stdSign (W × Fin 2))) a b X :=
  (Classical.choose_spec
    (exists_hopGauge (splitSign B (stdSign (W × Fin 2))) (stdSign (W × Fin 2)))).2 a b X hb ha

/-- Fermionic Fock product along the region `B`. -/
def fockJoin (B : Finset W) (ψ₁ ψ₂ : Fock (W × Fin 2)) : Fock (W × Fin 2) :=
  WithLp.toLp 2 fun X => (hopGaugeSplit B X : ℂ) * ψ₁ (partIn B X) * ψ₂ (partOut B X)

lemma fockJoin_apply (B : Finset W) (ψ₁ ψ₂ : Fock (W × Fin 2)) (X : Finset (W × Fin 2)) :
    fockJoin B ψ₁ ψ₂ X = (hopGaugeSplit B X : ℂ) * ψ₁ (partIn B X) * ψ₂ (partOut B X) := rfl

lemma fockJoin_zero_left (B : Finset W) (ψ₂ : Fock (W × Fin 2)) :
    fockJoin B 0 ψ₂ = 0 := by ext X; simp [fockJoin_apply]

lemma fockJoin_zero_right (B : Finset W) (ψ₁ : Fock (W × Fin 2)) :
    fockJoin B ψ₁ 0 = 0 := by ext X; simp [fockJoin_apply]

lemma fockJoin_add_left (B : Finset W) (ψ₁ φ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B (ψ₁ + φ₁) ψ₂ = fockJoin B ψ₁ ψ₂ + fockJoin B φ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.add_apply]; ring

lemma fockJoin_add_right (B : Finset W) (ψ₁ ψ₂ φ₂ : Fock (W × Fin 2)) :
    fockJoin B ψ₁ (ψ₂ + φ₂) = fockJoin B ψ₁ ψ₂ + fockJoin B ψ₁ φ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.add_apply]; ring

lemma fockJoin_sub_left (B : Finset W) (ψ₁ φ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B (ψ₁ - φ₁) ψ₂ = fockJoin B ψ₁ ψ₂ - fockJoin B φ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.sub_apply]; ring

lemma fockJoin_sub_right (B : Finset W) (ψ₁ ψ₂ φ₂ : Fock (W × Fin 2)) :
    fockJoin B ψ₁ (ψ₂ - φ₂) = fockJoin B ψ₁ ψ₂ - fockJoin B ψ₁ φ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.sub_apply]; ring

lemma fockJoin_neg_left (B : Finset W) (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B (-ψ₁) ψ₂ = -fockJoin B ψ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.neg_apply]; ring

lemma fockJoin_neg_right (B : Finset W) (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B ψ₁ (-ψ₂) = -fockJoin B ψ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.neg_apply]; ring

lemma fockJoin_smul_left (B : Finset W) (c : ℂ) (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B (c • ψ₁) ψ₂ = c • fockJoin B ψ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma fockJoin_smul_right (B : Finset W) (c : ℂ) (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    fockJoin B ψ₁ (c • ψ₂) = c • fockJoin B ψ₁ ψ₂ := by
  ext X; simp only [fockJoin_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma projectionOp_fockJoin (B : Finset W) (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    projectionOp W (fockJoin B ψ₁ ψ₂) =
      fockJoin B (projectionOp W ψ₁) (projectionOp W ψ₂) := by
  ext X
  change (if NoDouble X then fockJoin B ψ₁ ψ₂ X else 0) =
    (hopGaugeSplit B X : ℂ) *
      (if NoDouble (partIn B X) then ψ₁ (partIn B X) else 0) *
      (if NoDouble (partOut B X) then ψ₂ (partOut B X) else 0)
  simp only [noDouble_iff_parts B X]
  by_cases h1 : NoDouble (partIn B X) <;> by_cases h2 : NoDouble (partOut B X) <;>
    simp [h1, h2, fockJoin_apply]

lemma fockJoin_mem_projectedSpace (B : Finset W) {ψ₁ ψ₂ : Fock (W × Fin 2)}
    (h1 : ψ₁ ∈ projectedSpace W) (h2 : ψ₂ ∈ projectedSpace W) :
    fockJoin B ψ₁ ψ₂ ∈ projectedSpace W := by
  intro X hnd
  rw [noDouble_iff_parts B X] at hnd
  rw [fockJoin_apply]
  by_cases h1' : NoDouble (partIn B X)
  · have h2' : ¬NoDouble (partOut B X) := fun h => hnd ⟨h1', h⟩
    simp [h2 _ h2']
  · simp [h1 _ h1']

lemma fockJoin_mem_electronSector (B : Finset W) {n₁ n₂ : ℕ}
    {ψ₁ ψ₂ : Fock (W × Fin 2)}
    (h1 : ψ₁ ∈ electronSector (W × Fin 2) n₁)
    (h2 : ψ₂ ∈ electronSector (W × Fin 2) n₂) :
    fockJoin B ψ₁ ψ₂ ∈ electronSector (W × Fin 2) (n₁ + n₂) := by
  intro X hcard
  rw [fockJoin_apply]
  have hsum := card_partIn_add_partOut B X
  by_cases hc1 : (partIn B X).card = n₁
  · have hc2 : (partOut B X).card ≠ n₂ := by omega
    simp [h2 _ hc2]
  · simp [h1 _ hc1]

lemma fockJoin_suppSites {B B₂ : Finset W} {ψ₁ ψ₂ : Fock (W × Fin 2)}
    (h₂ : SuppSites B₂ ψ₂) : SuppSites (B ∪ B₂) (fockJoin B ψ₁ ψ₂) := by
  intro X hX p hp
  rw [fockJoin_apply] at hX
  have hne2 : ψ₂ (partOut B X) ≠ 0 := right_ne_zero_of_mul hX
  by_cases hpB : p.1 ∈ B
  · exact Finset.mem_union_left B₂ hpB
  · exact Finset.mem_union_right B
      (h₂ (partOut B X) hne2 p (Finset.mem_filter.mpr ⟨hp, hpB⟩))

lemma fockJoin_fixedCount_self {B : Finset W} {n₁ : ℕ}
    {ψ₁ ψ₂ : Fock (W × Fin 2)} (h1 : ψ₁ ∈ electronSector (W × Fin 2) n₁) :
    FixedCountIn B n₁ (fockJoin B ψ₁ ψ₂) := by
  intro X hX
  rw [fockJoin_apply] at hX
  have hne1 : ψ₁ (partIn B X) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hX)
  by_contra hc
  exact hne1 (h1 (partIn B X) hc)

lemma fockJoin_fixedCount_other {B D : Finset W} (hd : Disjoint D B) {n : ℕ}
    {ψ₁ ψ₂ : Fock (W × Fin 2)} (h2 : FixedCountIn D n ψ₂) :
    FixedCountIn D n (fockJoin B ψ₁ ψ₂) := by
  intro X hX
  rw [fockJoin_apply] at hX
  have hne2 : ψ₂ (partOut B X) ≠ 0 := right_ne_zero_of_mul hX
  have hfilt : X.filter (fun p => p.1 ∈ D) = (partOut B X).filter (fun p => p.1 ∈ D) := by
    ext p
    simp only [partOut, Finset.mem_filter]
    exact ⟨fun ⟨hp, hpD⟩ => ⟨⟨hp, Finset.disjoint_left.mp hd hpD⟩, hpD⟩,
      fun ⟨⟨hp, _⟩, hpD⟩ => ⟨hp, hpD⟩⟩
  rw [hfilt]
  exact h2 (partOut B X) hne2

/-- Inner product factorization for `fockJoin`. -/
theorem inner_fockJoin (B : Finset W) {ψ₁ φ₁ ψ₂ φ₂ : Fock (W × Fin 2)}
    (hψ₁ : SuppSites B ψ₁) (hψ₂ : SuppSites Bᶜ ψ₂) :
    ⟪fockJoin B ψ₁ ψ₂, fockJoin B φ₁ φ₂⟫_ℂ = ⟪ψ₁, φ₁⟫_ℂ * ⟪ψ₂, φ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  let Dom1 := Finset.univ.filter fun Y₁ : Finset (W × Fin 2) => ∀ p ∈ Y₁, p.1 ∈ B
  let Dom2 := Finset.univ.filter fun Y₂ : Finset (W × Fin 2) => ∀ p ∈ Y₂, p.1 ∉ B
  have hR1 : ∑ Y₁ : Finset (W × Fin 2), ⟪ψ₁ Y₁, φ₁ Y₁⟫_ℂ = ∑ Y₁ ∈ Dom1, ⟪ψ₁ Y₁, φ₁ Y₁⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y₁ _ => ?_
    by_cases h : ∀ p ∈ Y₁, p.1 ∈ B
    · exact (ite_eq_left h).symm
    · have h0 : ψ₁ Y₁ = 0 := by by_contra hne; exact h (hψ₁ Y₁ hne)
      rw [ite_eq_right h, h0, inner_zero_left]
  have hR2 : ∑ Y₂ : Finset (W × Fin 2), ⟪ψ₂ Y₂, φ₂ Y₂⟫_ℂ = ∑ Y₂ ∈ Dom2, ⟪ψ₂ Y₂, φ₂ Y₂⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y₂ _ => ?_
    by_cases h : ∀ p ∈ Y₂, p.1 ∉ B
    · exact (ite_eq_left h).symm
    · have h0 : ψ₂ Y₂ = 0 := by
        by_contra hne
        exact h fun p hp => Finset.mem_compl.mp (hψ₂ Y₂ hne p hp)
      rw [ite_eq_right h, h0, inner_zero_left]
  rw [hR1, hR2, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun X _ => (partIn B X, partOut B X)) ?_ ?_ ?_ ?_
  · intro X _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => (Finset.mem_filter.mp hp).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => (Finset.mem_filter.mp hp).2⟩⟩
  · intro X₁ _ X₂ _ heq
    rw [← partIn_union_partOut B X₁, ← partIn_union_partOut B X₂,
      (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
  · rintro ⟨Y₁, Y₂⟩ hY
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hY
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    exact ⟨Y₁ ∪ Y₂, Finset.mem_univ _,
      Prod.ext (partIn_of_union c1 c2) (partOut_of_union c1 c2)⟩
  · intro X _
    simp only [fockJoin_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsqC : ((hopGaugeSplit B X : ℂ) * (hopGaugeSplit B X : ℂ)) = 1 := by
      exact_mod_cast hopGaugeSplit_sq B X
    calc (hopGaugeSplit B X : ℂ) * φ₁ (partIn B X) * φ₂ (partOut B X) *
          ((hopGaugeSplit B X : ℂ) * starRingEnd ℂ (ψ₁ (partIn B X)) *
            starRingEnd ℂ (ψ₂ (partOut B X)))
        = ((hopGaugeSplit B X : ℂ) * (hopGaugeSplit B X : ℂ)) *
            ((φ₁ (partIn B X) * starRingEnd ℂ (ψ₁ (partIn B X))) *
              (φ₂ (partOut B X) * starRingEnd ℂ (ψ₂ (partOut B X)))) := by ring
      _ = (φ₁ (partIn B X) * starRingEnd ℂ (ψ₁ (partIn B X))) *
            (φ₂ (partOut B X) * starRingEnd ℂ (ψ₂ (partOut B X))) := by rw [hsqC, one_mul]

lemma norm_fockJoin (B : Finset W) {ψ₁ ψ₂ : Fock (W × Fin 2)}
    (hψ₁ : SuppSites B ψ₁) (hψ₂ : SuppSites Bᶜ ψ₂) :
    ‖fockJoin B ψ₁ ψ₂‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
  have hsq : ‖fockJoin B ψ₁ ψ₂‖ ^ 2 = (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by
    have hC := congrArg Complex.re (inner_fockJoin B (φ₁ := ψ₁) (φ₂ := ψ₂) hψ₁ hψ₂)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hC
    simp [Complex.mul_re, ← Complex.ofReal_pow] at hC
    rw [hC, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Local operators in `S ⊆ B` act strictly on the left factor of `fockJoin B`. -/
theorem LocalOn.fockJoin_left {S B : Finset W} (hSB : S ⊆ B)
    {A : Module.End ℂ (Fock (W × Fin 2))} (hA : LocalOn S A)
    (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    A (fockJoin B ψ₁ ψ₂) = fockJoin B (A ψ₁) ψ₂ := by
  induction hA generalizing ψ₁ with
  | zero => simp [fockJoin_zero_left]
  | one => rfl
  | @gen a b ha hb =>
    have haB : a.1 ∈ B := hSB ha
    have hbB : b.1 ∈ B := hSB hb
    ext X
    rw [fockJoin_apply]
    by_cases hab : a = b
    · subst hab
      rw [create_annihilate_self_apply, create_annihilate_self_apply]
      have ha_iff : a ∈ partIn B X ↔ a ∈ X := by simp [partIn, haB]
      simp only [ha_iff, fockJoin_apply]
      split_ifs <;> ring
    · rw [create_annihilate_apply hab, create_annihilate_apply hab]
      have ha_iff : a ∈ partIn B X ↔ a ∈ X := by simp [partIn, haB]
      have hb_iff : b ∈ partIn B X ↔ b ∈ X := by simp [partIn, hbB]
      by_cases hc : a ∈ X ∧ b ∉ X
      · have hc' : a ∈ partIn B X ∧ b ∉ partIn B X := ⟨ha_iff.mpr hc.1, mt hb_iff.mp hc.2⟩
        rw [ite_eq_left hc, ite_eq_left hc', fockJoin_apply]
        have hp_in : partIn B (hopTo b a X) = hopTo b a (partIn B X) := by
          ext p
          simp only [partIn, hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpb : p = b
          · subst hpb; simp [hbB]
          · simp [hpb, and_assoc]
        have hp_out : partOut B (hopTo b a X) = partOut B X := by
          ext p
          simp only [partOut, hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpb : p = b
          · subst hpb; simp [hbB]
          · by_cases hpa : p = a
            · subst hpa; simp [haB]
            · simp [hpb, hpa]
        rw [hp_in, hp_out, hopGaugeSplit_hop B hc.1 hc.2,
          hopAmp_splitSign_left B (stdSign _) haB hbB X]
        have hsqC : ((hopGaugeSplit B (hopTo b a X) : ℂ) *
            (hopGaugeSplit B (hopTo b a X) : ℂ)) = 1 := by
          exact_mod_cast hopGaugeSplit_sq B (hopTo b a X)
        push_cast
        calc (hopGaugeSplit B (hopTo b a X) : ℂ) * (hopGaugeSplit B X : ℂ) *
              (hopAmp (stdSign (W × Fin 2)) b a (partIn B X) : ℂ) *
              ((hopGaugeSplit B (hopTo b a X) : ℂ) *
                ψ₁ (hopTo b a (partIn B X)) * ψ₂ (partOut B X))
            = ((hopGaugeSplit B (hopTo b a X) : ℂ) * (hopGaugeSplit B (hopTo b a X) : ℂ)) *
                ((hopGaugeSplit B X : ℂ) *
                  ((hopAmp (stdSign (W × Fin 2)) b a (partIn B X) : ℂ) *
                    ψ₁ (hopTo b a (partIn B X))) * ψ₂ (partOut B X)) := by ring
          _ = _ := by rw [hsqC, one_mul]
      · have hc' : ¬(a ∈ partIn B X ∧ b ∉ partIn B X) := fun h =>
          hc ⟨ha_iff.mp h.1, fun hbX => h.2 (hb_iff.mpr hbX)⟩
        simp [hc, hc']
  | add _ _ ih1 ih2 =>
    rw [LinearMap.add_apply, ih1, ih2, ← fockJoin_add_left, LinearMap.add_apply]
  | sub _ _ ih1 ih2 =>
    rw [LinearMap.sub_apply, ih1, ih2, ← fockJoin_sub_left, LinearMap.sub_apply]
  | neg _ ih =>
    rw [LinearMap.neg_apply, ih, ← fockJoin_neg_left, LinearMap.neg_apply]
  | smul c _ ih =>
    rw [LinearMap.smul_apply, ih, ← fockJoin_smul_left, LinearMap.smul_apply]
  | mul _ _ ih1 ih2 =>
    rw [Module.End.mul_apply, ih2, ih1, Module.End.mul_apply]

/-- Local operators in `S` disjoint from `B` act strictly on the right factor of `fockJoin B`. -/
theorem LocalOn.fockJoin_right {S B : Finset W} (hd : Disjoint S B)
    {A : Module.End ℂ (Fock (W × Fin 2))} (hA : LocalOn S A)
    (ψ₁ ψ₂ : Fock (W × Fin 2)) :
    A (fockJoin B ψ₁ ψ₂) = fockJoin B ψ₁ (A ψ₂) := by
  induction hA generalizing ψ₂ with
  | zero => simp [fockJoin_zero_right]
  | one => rfl
  | @gen a b ha hb =>
    have haB : a.1 ∉ B := Finset.disjoint_left.mp hd ha
    have hbB : b.1 ∉ B := Finset.disjoint_left.mp hd hb
    ext X
    rw [fockJoin_apply]
    by_cases hab : a = b
    · subst hab
      rw [create_annihilate_self_apply, create_annihilate_self_apply]
      have ha_iff : a ∈ partOut B X ↔ a ∈ X := by simp [partOut, haB]
      simp only [ha_iff, fockJoin_apply]
      split_ifs <;> ring
    · rw [create_annihilate_apply hab, create_annihilate_apply hab]
      have ha_iff : a ∈ partOut B X ↔ a ∈ X := by simp [partOut, haB]
      have hb_iff : b ∈ partOut B X ↔ b ∈ X := by simp [partOut, hbB]
      by_cases hc : a ∈ X ∧ b ∉ X
      · have hc' : a ∈ partOut B X ∧ b ∉ partOut B X := ⟨ha_iff.mpr hc.1, mt hb_iff.mp hc.2⟩
        rw [ite_eq_left hc, ite_eq_left hc', fockJoin_apply]
        have hp_in : partIn B (hopTo b a X) = partIn B X := by
          ext p
          simp only [partIn, hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpb : p = b
          · subst hpb; simp [hbB]
          · by_cases hpa : p = a
            · subst hpa; simp [haB]
            · simp [hpb, hpa]
        have hp_out : partOut B (hopTo b a X) = hopTo b a (partOut B X) := by
          ext p
          simp only [partOut, hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpb : p = b
          · subst hpb; simp [hbB]
          · simp [hpb, and_assoc]
        rw [hp_in, hp_out, hopGaugeSplit_hop B hc.1 hc.2,
          hopAmp_splitSign_right B (stdSign _) haB hbB X]
        have hsqC : ((hopGaugeSplit B (hopTo b a X) : ℂ) *
            (hopGaugeSplit B (hopTo b a X) : ℂ)) = 1 := by
          exact_mod_cast hopGaugeSplit_sq B (hopTo b a X)
        push_cast
        calc (hopGaugeSplit B (hopTo b a X) : ℂ) * (hopGaugeSplit B X : ℂ) *
              (hopAmp (stdSign (W × Fin 2)) b a (partOut B X) : ℂ) *
              ((hopGaugeSplit B (hopTo b a X) : ℂ) *
                ψ₁ (partIn B X) * ψ₂ (hopTo b a (partOut B X)))
            = ((hopGaugeSplit B (hopTo b a X) : ℂ) * (hopGaugeSplit B (hopTo b a X) : ℂ)) *
                ((hopGaugeSplit B X : ℂ) * ψ₁ (partIn B X) *
                  ((hopAmp (stdSign (W × Fin 2)) b a (partOut B X) : ℂ) *
                    ψ₂ (hopTo b a (partOut B X)))) := by ring
          _ = _ := by rw [hsqC, one_mul]
      · have hc' : ¬(a ∈ partOut B X ∧ b ∉ partOut B X) := fun h =>
          hc ⟨ha_iff.mp h.1, fun hbX => h.2 (hb_iff.mpr hbX)⟩
        simp [hc, hc']
  | add _ _ ih1 ih2 =>
    rw [LinearMap.add_apply, ih1, ih2, ← fockJoin_add_right, LinearMap.add_apply]
  | sub _ _ ih1 ih2 =>
    rw [LinearMap.sub_apply, ih1, ih2, ← fockJoin_sub_right, LinearMap.sub_apply]
  | neg _ ih =>
    rw [LinearMap.neg_apply, ih, ← fockJoin_neg_right, LinearMap.neg_apply]
  | smul c _ ih =>
    rw [LinearMap.smul_apply, ih, ← fockJoin_smul_right, LinearMap.smul_apply]
  | mul _ _ ih1 ih2 =>
    rw [Module.End.mul_apply, ih2, ih1, Module.End.mul_apply]

lemma expect_compress_fockJoin_left {S B : Finset W} (hSB : S ⊆ B)
    {A : Module.End ℂ (Fock (W × Fin 2))} (hA : LocalOn S A)
    {ψ₁ ψ₂ : Fock (W × Fin 2)} (hsupp₁ : SuppSites B ψ₁) (hsupp₂ : SuppSites Bᶜ ψ₂)
    (hproj₂ : ψ₂ ∈ projectedSpace W) :
    expect (projectionOp W * A * projectionOp W) (fockJoin B ψ₁ ψ₂) =
      expect (projectionOp W * A * projectionOp W) ψ₁ * ‖ψ₂‖ ^ 2 := by
  have happ : (projectionOp W * A * projectionOp W) (fockJoin B ψ₁ ψ₂) =
      fockJoin B ((projectionOp W * A * projectionOp W) ψ₁) ψ₂ := by
    rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_fockJoin,
      hA.fockJoin_left hSB, projectionOp_fockJoin,
      projectionOp_eq_self hproj₂, projectionOp_eq_self hproj₂]
    simp only [Module.End.mul_apply]
  unfold expect
  rw [happ, inner_fockJoin B hsupp₁ hsupp₂, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

lemma expect_compress_fockJoin_right {S B : Finset W} (hd : Disjoint S B)
    {A : Module.End ℂ (Fock (W × Fin 2))} (hA : LocalOn S A)
    {ψ₁ ψ₂ : Fock (W × Fin 2)} (hsupp₁ : SuppSites B ψ₁) (hsupp₂ : SuppSites Bᶜ ψ₂)
    (hproj₁ : ψ₁ ∈ projectedSpace W) :
    expect (projectionOp W * A * projectionOp W) (fockJoin B ψ₁ ψ₂) =
      ‖ψ₁‖ ^ 2 * expect (projectionOp W * A * projectionOp W) ψ₂ := by
  have happ : (projectionOp W * A * projectionOp W) (fockJoin B ψ₁ ψ₂) =
      fockJoin B ψ₁ ((projectionOp W * A * projectionOp W) ψ₂) := by
    rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_fockJoin,
      hA.fockJoin_right hd, projectionOp_fockJoin,
      projectionOp_eq_self hproj₁, projectionOp_eq_self hproj₁]
    simp only [Module.End.mul_apply]
  unfold expect
  rw [happ, inner_fockJoin B hsupp₁ hsupp₂, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

/-- Hopping across the boundary of a fixed-electron-count region `D` has zero expectation. -/
lemma expect_hop_cross_eq_zero {D : Finset W} {n : ℕ} {Ψ : Fock (W × Fin 2)}
    (hproj : Ψ ∈ projectedSpace W) (hfix : FixedCountIn D n Ψ)
    {u v : W} (hcross : (u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D)) :
    expect (projectionOp W * (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) *
      projectionOp W) Ψ = 0 := by
  have huv : u ≠ v := by
    rintro rfl
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  unfold expect
  rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hproj]
  suffices h0 : ⟪Ψ, (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) Ψ⟫_ℂ = 0 by
    have heq : ⟪Ψ, projectionOp W ((-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) Ψ)⟫_ℂ =
        ⟪Ψ, (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) Ψ⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun X _ => ?_
      change ⟪Ψ X, if NoDouble X then _ else 0⟫_ℂ = _
      by_cases hnd : NoDouble X
      · simp [hnd]
      · simp [hnd, hproj X hnd]
    rw [heq, h0, Complex.zero_re]
  rw [LinearMap.neg_apply, inner_neg_right, LinearMap.sum_apply, inner_sum]
  suffices hσ : ∀ σ : Fin 2, ⟪Ψ, (create (u, σ) * annihilate (v, σ)) Ψ⟫_ℂ = 0 by
    rw [Finset.sum_eq_zero fun σ _ => hσ σ, neg_zero]
  intro σ
  have hne : ((u, σ) : W × Fin 2) ≠ (v, σ) := fun h => huv (Prod.ext_iff.mp h).1
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun X _ => ?_
  by_cases hΨX : Ψ X = 0
  · simp [hΨX]
  have hcardX : (X.filter fun p => p.1 ∈ D).card = n := hfix X hΨX
  rw [create_annihilate_apply hne]
  by_cases hc : (u, σ) ∈ X ∧ (v, σ) ∉ X
  · rw [ite_eq_left hc]
    have hΨ_hop : Ψ (hopTo (v, σ) (u, σ) X) = 0 := by
      by_contra hne'
      have hcard' := hfix (hopTo (v, σ) (u, σ) X) hne'
      rcases hcross with ⟨huD, hvD⟩ | ⟨huD, hvD⟩
      · have hfilt : (hopTo (v, σ) (u, σ) X).filter (fun p => p.1 ∈ D) =
            (X.filter fun p => p.1 ∈ D).erase (u, σ) := by
          ext p
          simp only [hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpv : p = (v, σ)
          · subst hpv; simp [hvD]
          · by_cases hpu : p = (u, σ)
            · subst hpu; simp [hne, huD]
            · simp [hpv, hpu]
        have hmem : (u, σ) ∈ X.filter (fun p => p.1 ∈ D) := Finset.mem_filter.mpr ⟨hc.1, huD⟩
        have hpos : 0 < (X.filter fun p => p.1 ∈ D).card := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [hfilt, Finset.card_erase_of_mem hmem] at hcard'
        omega
      · have hfilt : (hopTo (v, σ) (u, σ) X).filter (fun p => p.1 ∈ D) =
            insert (v, σ) (X.filter fun p => p.1 ∈ D) := by
          ext p
          simp only [hopTo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hpv : p = (v, σ)
          · subst hpv; simp [hvD]
          · by_cases hpu : p = (u, σ)
            · subst hpu; simp [hne, huD]
            · simp [hpv, hpu]
        have hnot : (v, σ) ∉ X.filter (fun p => p.1 ∈ D) :=
          fun h => hc.2 (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.card_insert_of_notMem hnot] at hcard'
        omega
    simp [hΨ_hop]
  · simp [hc]

end FockProduct

/-! ### Isometric embedding of Fock space along an injective site map -/

section FockLift

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

def embOrb (f : V₁ ↪ V₂) : V₁ × Fin 2 ↪ V₂ × Fin 2 where
  toFun p := (f p.1, p.2)
  inj' _ _ h := Prod.ext (f.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

def comapSignEmb {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (s : SignRule ι₂) : SignRule ι₁ where
  sgn k i := s.sgn (e k) (e i)
  sq_one k i := s.sq_one (e k) (e i)
  anti k i h := s.anti (e k) (e i) fun he => h (e.injective he)

omit [Fintype V₁] [Fintype V₂] in
lemma hopAmp_map_emb (f : V₁ ↪ V₂) (s : SignRule (V₂ × Fin 2))
    (a b : V₁ × Fin 2) (Y : Finset (V₁ × Fin 2)) :
    hopAmp s (embOrb f a) (embOrb f b) (Y.map (embOrb f)) =
      hopAmp (comapSignEmb (embOrb f) s) a b Y := by
  unfold hopAmp
  rw [← Finset.map_erase, Finset.prod_map]
  rfl

omit [Fintype V₁] [Fintype V₂] in
lemma hopTo_map_emb (f : V₁ ↪ V₂) (a b : V₁ × Fin 2) (Y : Finset (V₁ × Fin 2)) :
    hopTo (embOrb f a) (embOrb f b) (Y.map (embOrb f)) =
      (hopTo a b Y).map (embOrb f) := by
  unfold hopTo
  rw [Finset.map_insert, Finset.map_erase]

def hopGaugeEmb (f : V₁ ↪ V₂) : Finset (V₁ × Fin 2) → ℝ :=
  Classical.choose (exists_hopGauge (stdSign (V₁ × Fin 2))
    (comapSignEmb (embOrb f) (stdSign (V₂ × Fin 2))))

omit [DecidableEq V₂] in
lemma hopGaugeEmb_sq (f : V₁ ↪ V₂) (Y : Finset (V₁ × Fin 2)) :
    hopGaugeEmb f Y * hopGaugeEmb f Y = 1 :=
  (Classical.choose_spec (exists_hopGauge (stdSign (V₁ × Fin 2))
    (comapSignEmb (embOrb f) (stdSign (V₂ × Fin 2))))).1 Y

omit [DecidableEq V₂] in
lemma hopGaugeEmb_hop (f : V₁ ↪ V₂) {a b : V₁ × Fin 2} {Y : Finset (V₁ × Fin 2)}
    (hb : b ∈ Y) (ha : a ∉ Y) :
    hopAmp (comapSignEmb (embOrb f) (stdSign (V₂ × Fin 2))) a b Y =
      hopGaugeEmb f (hopTo a b Y) * hopGaugeEmb f Y * hopAmp (stdSign (V₁ × Fin 2)) a b Y :=
  (Classical.choose_spec (exists_hopGauge (stdSign (V₁ × Fin 2))
    (comapSignEmb (embOrb f) (stdSign (V₂ × Fin 2))))).2 a b Y hb ha

def preimageOrb (f : V₁ ↪ V₂) (X : Finset (V₂ × Fin 2)) : Finset (V₁ × Fin 2) :=
  Finset.univ.filter fun p => embOrb f p ∈ X

omit [Fintype V₂] in
lemma preimageOrb_map (f : V₁ ↪ V₂) (Y : Finset (V₁ × Fin 2)) :
    preimageOrb f (Y.map (embOrb f)) = Y := by
  ext p; simp [preimageOrb]

omit [DecidableEq V₁] [Fintype V₂] in
lemma map_preimageOrb_eq_iff (f : V₁ ↪ V₂) (X : Finset (V₂ × Fin 2)) :
    (preimageOrb f X).map (embOrb f) = X ↔ ∀ q ∈ X, q.1 ∈ Finset.univ.image f := by
  constructor
  · intro h q hq
    rw [← h] at hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p.1)
  · intro h
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp hp).2
    · intro hq
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (h q hq)
      have heq : embOrb f (u, q.2) = q := Prod.ext hu rfl
      refine Finset.mem_map.mpr ⟨(u, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
      rwa [heq]

/-- Isometric Fock lift along an injective site map `f : V₁ ↪ V₂`. -/
def liftEmb (f : V₁ ↪ V₂) : Fock (V₁ × Fin 2) →ₗ[ℂ] Fock (V₂ × Fin 2) where
  toFun ψ := WithLp.toLp 2 fun X =>
    if (preimageOrb f X).map (embOrb f) = X then
      (hopGaugeEmb f (preimageOrb f X) : ℂ) * ψ (preimageOrb f X)
    else 0
  map_add' ψ φ := by
    ext X; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext X; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

lemma liftEmb_apply_map (f : V₁ ↪ V₂) (ψ : Fock (V₁ × Fin 2)) (Y : Finset (V₁ × Fin 2)) :
    liftEmb f ψ (Y.map (embOrb f)) = (hopGaugeEmb f Y : ℂ) * ψ Y := by
  change (if (preimageOrb f (Y.map (embOrb f))).map (embOrb f) = Y.map (embOrb f) then _ else 0) = _
  simp [preimageOrb_map]

lemma liftEmb_apply_of_not (f : V₁ ↪ V₂) (ψ : Fock (V₁ × Fin 2)) {X : Finset (V₂ × Fin 2)}
    (h : (preimageOrb f X).map (embOrb f) ≠ X) :
    liftEmb f ψ X = 0 :=
  ite_eq_right h

lemma liftEmb_suppSites (f : V₁ ↪ V₂) (ψ : Fock (V₁ × Fin 2)) :
    SuppSites (Finset.univ.image f) (liftEmb f ψ) := by
  intro X hX
  by_cases h : (preimageOrb f X).map (embOrb f) = X
  · exact (map_preimageOrb_eq_iff f X).mp h
  · exact absurd (liftEmb_apply_of_not f ψ h) hX

lemma inner_liftEmb (f : V₁ ↪ V₂) (ψ φ : Fock (V₁ × Fin 2)) :
    ⟪liftEmb f ψ, liftEmb f φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hinj : Function.Injective (fun Y : Finset (V₁ × Fin 2) => Y.map (embOrb f)) :=
    Finset.map_injective (embOrb f)
  have hout : ∀ X : Finset (V₂ × Fin 2),
      X ∉ Set.range (fun Y : Finset (V₁ × Fin 2) => Y.map (embOrb f)) →
        ⟪liftEmb f ψ X, liftEmb f φ X⟫_ℂ = 0 := by
    intro X hX
    have hne : (preimageOrb f X).map (embOrb f) ≠ X := fun he => hX ⟨_, he⟩
    simp [liftEmb_apply_of_not f ψ hne]
  refine (Fintype.sum_of_injective _ hinj _ _ hout fun Y => ?_).symm
  simp only [liftEmb_apply_map, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsqC : ((hopGaugeEmb f Y : ℂ) * (hopGaugeEmb f Y : ℂ)) = 1 := by
    exact_mod_cast hopGaugeEmb_sq f Y
  calc ⟪ψ Y, φ Y⟫_ℂ
      = 1 * (φ Y * starRingEnd ℂ (ψ Y)) := by simp [RCLike.inner_apply]
    _ = ((hopGaugeEmb f Y : ℂ) * (hopGaugeEmb f Y : ℂ)) * (φ Y * starRingEnd ℂ (ψ Y)) := by
        rw [hsqC]
    _ = (hopGaugeEmb f Y : ℂ) * φ Y * ((hopGaugeEmb f Y : ℂ) * starRingEnd ℂ (ψ Y)) := by ring

lemma norm_liftEmb (f : V₁ ↪ V₂) (ψ : Fock (V₁ × Fin 2)) :
    ‖liftEmb f ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftEmb f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hC := congrArg Complex.re (inner_liftEmb f ψ ψ)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hC
    simpa [← Complex.ofReal_pow] using hC
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] in
lemma noDouble_map_embOrb (f : V₁ ↪ V₂) (Y : Finset (V₁ × Fin 2)) :
    NoDouble (Y.map (embOrb f)) ↔ NoDouble Y := by
  constructor
  · intro h x hx
    exact h (f x) ⟨Finset.mem_map.mpr ⟨(x, 0), hx.1, rfl⟩,
      Finset.mem_map.mpr ⟨(x, 1), hx.2, rfl⟩⟩
  · intro h w hw
    obtain ⟨p0, hp0, he0⟩ := Finset.mem_map.mp hw.1
    obtain ⟨p1, hp1, he1⟩ := Finset.mem_map.mp hw.2
    have hx : p0.1 = p1.1 := f.injective ((congrArg Prod.fst he0).trans (congrArg Prod.fst he1).symm)
    have hs0 : p0.2 = 0 := congrArg Prod.snd he0
    have hs1 : p1.2 = 1 := congrArg Prod.snd he1
    have hm0 : (p0.1, 0) ∈ Y := by rwa [← hs0]
    have hm1 : (p0.1, 1) ∈ Y := by rwa [hx, ← hs1]
    exact h p0.1 ⟨hm0, hm1⟩

lemma projectionOp_liftEmb (f : V₁ ↪ V₂) (ψ : Fock (V₁ × Fin 2)) :
    projectionOp V₂ (liftEmb f ψ) = liftEmb f (projectionOp V₁ ψ) := by
  ext X
  by_cases h : (preimageOrb f X).map (embOrb f) = X
  · rw [← h]
    change (if NoDouble ((preimageOrb f X).map (embOrb f)) then
        liftEmb f ψ ((preimageOrb f X).map (embOrb f)) else 0) =
      liftEmb f (projectionOp V₁ ψ) ((preimageOrb f X).map (embOrb f))
    simp only [noDouble_map_embOrb, liftEmb_apply_map]
    change (if NoDouble (preimageOrb f X) then _ else 0) =
      _ * (if NoDouble (preimageOrb f X) then ψ (preimageOrb f X) else 0)
    split_ifs <;> ring
  · change (if NoDouble X then liftEmb f ψ X else 0) = liftEmb f (projectionOp V₁ ψ) X
    simp [liftEmb_apply_of_not f _ h]

lemma liftEmb_mem_projectedSpace (f : V₁ ↪ V₂) {ψ : Fock (V₁ × Fin 2)}
    (hψ : ψ ∈ projectedSpace V₁) : liftEmb f ψ ∈ projectedSpace V₂ := by
  intro X hnd
  rw [← projectionOp_eq_self hψ, ← projectionOp_liftEmb]
  change (if NoDouble X then _ else 0) = 0
  simp [hnd]

lemma liftEmb_mem_electronSector (f : V₁ ↪ V₂) {n : ℕ} {ψ : Fock (V₁ × Fin 2)}
    (hψ : ψ ∈ electronSector (V₁ × Fin 2) n) :
    liftEmb f ψ ∈ electronSector (V₂ × Fin 2) n := by
  intro X hcard
  by_cases h : (preimageOrb f X).map (embOrb f) = X
  · rw [← h, liftEmb_apply_map]
    rw [← h, Finset.card_map] at hcard
    simp [hψ _ hcard]
  · exact liftEmb_apply_of_not f ψ h

/-- Exact covariance of every bilinear `c†_a c_b` under `liftEmb f`. -/
theorem create_annihilate_liftEmb (f : V₁ ↪ V₂) (a b : V₁ × Fin 2) (ψ : Fock (V₁ × Fin 2)) :
    (create (embOrb f a) * annihilate (embOrb f b)) (liftEmb f ψ) =
      liftEmb f ((create a * annihilate b) ψ) := by
  ext X
  by_cases hab : a = b
  · subst hab
    rw [create_annihilate_self_apply]
    by_cases h : (preimageOrb f X).map (embOrb f) = X
    · rw [← h]
      simp only [liftEmb_apply_map, create_annihilate_self_apply, Finset.mem_map']
      split_ifs <;> ring
    · rw [liftEmb_apply_of_not f _ h, liftEmb_apply_of_not f _ h]
      split_ifs <;> rfl
  · have hne : embOrb f a ≠ embOrb f b := fun he => hab ((embOrb f).injective he)
    rw [create_annihilate_apply hne]
    by_cases h : (preimageOrb f X).map (embOrb f) = X
    · set Y := preimageOrb f X
      rw [← h]
      simp only [Finset.mem_map', liftEmb_apply_map, create_annihilate_apply hab]
      by_cases hc : a ∈ Y ∧ b ∉ Y
      · rw [ite_eq_left hc, ite_eq_left hc, hopTo_map_emb, liftEmb_apply_map, hopAmp_map_emb,
          hopGaugeEmb_hop f hc.1 hc.2]
        have hsqC : ((hopGaugeEmb f (hopTo b a Y) : ℂ) * (hopGaugeEmb f (hopTo b a Y) : ℂ)) = 1 := by
          exact_mod_cast hopGaugeEmb_sq f (hopTo b a Y)
        push_cast
        calc ((hopGaugeEmb f (hopTo b a Y) : ℂ) * (hopGaugeEmb f Y : ℂ) *
              (hopAmp (stdSign (V₁ × Fin 2)) b a Y : ℂ)) *
              ((hopGaugeEmb f (hopTo b a Y) : ℂ) * ψ (hopTo b a Y))
            = ((hopGaugeEmb f (hopTo b a Y) : ℂ) * (hopGaugeEmb f (hopTo b a Y) : ℂ)) *
                ((hopGaugeEmb f Y : ℂ) *
                  ((hopAmp (stdSign (V₁ × Fin 2)) b a Y : ℂ) * ψ (hopTo b a Y))) := by ring
          _ = _ := by rw [hsqC, one_mul]
      · simp [hc]
    · rw [liftEmb_apply_of_not f _ h]
      by_cases hc : embOrb f a ∈ X ∧ embOrb f b ∉ X
      · rw [ite_eq_left hc]
        have h' : (preimageOrb f (hopTo (embOrb f b) (embOrb f a) X)).map (embOrb f) ≠
            hopTo (embOrb f b) (embOrb f a) X := by
          intro hmap
          apply h
          rw [map_preimageOrb_eq_iff] at hmap ⊢
          intro q hq
          by_cases hqa : q = embOrb f a
          · subst hqa; exact Finset.mem_image_of_mem f (Finset.mem_univ a.1)
          · exact hmap q (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqa, hq⟩))
        rw [liftEmb_apply_of_not f _ h', mul_zero]
      · simp [hc]

lemma singletOp_liftEmb (f : V₁ ↪ V₂) (u v : V₁) (ψ : Fock (V₁ × Fin 2)) :
    singletOp (f u) (f v) (liftEmb f ψ) = liftEmb f (singletOp u v ψ) := by
  have hsite : ∀ (x : V₁) (χ : Fock (V₁ × Fin 2)),
      siteNumber (f x) (liftEmb f χ) = liftEmb f (siteNumber x χ) := by
    intro x χ
    unfold siteNumber
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => create_annihilate_liftEmb f (x, σ) (x, σ) χ
  have hsingle : ∀ (x : V₁) (χ : Fock (V₁ × Fin 2)),
      singleOp (f x) (liftEmb f χ) = liftEmb f (singleOp x χ) := by
    intro x χ
    have h2 : ∀ φ : Fock (V₁ × Fin 2),
        (2 : Module.End ℂ (Fock (V₂ × Fin 2))) (liftEmb f φ) =
          liftEmb f ((2 : Module.End ℂ (Fock (V₁ × Fin 2))) φ) := by
      intro φ
      rw [show (2 : Module.End ℂ (Fock (V₂ × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm,
        show (2 : Module.End ℂ (Fock (V₁ × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm]
      simp [map_add]
    unfold singleOp
    simp only [Module.End.mul_apply, LinearMap.sub_apply, h2, hsite, map_sub]
  have hspin : ∀ (a : Fin 3) (x : V₁) (χ : Fock (V₁ × Fin 2)),
      spinOp a (f x) (liftEmb f χ) = liftEmb f (spinOp a x χ) := by
    intro a x χ
    unfold spinOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← create_annihilate_liftEmb f (x, σ) (x, τ) χ]
    rfl
  unfold singletOp
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, hsingle, hspin, map_sub, map_smul, map_sum]

end FockLift

/-! ### Tile embeddings on `(ℤ / Mℤ)^d` and `localTerm` transport -/

section TileGeometry

variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero M] in
lemma tile_coord_add_lt {j : Fin d.toNat} (i : Tiles d.toNat L M) {k : ℕ} (hk : k < L) :
    (i j).val * L + k < M := by
  have hLp : 0 < L := NeZero.pos L
  have hlim : ((i j).val + 1) * L ≤ M := (Nat.le_div_iff_mul_le hLp).mp (i j).isLt
  rw [add_mul, one_mul] at hlim
  omega

/-- Embedding of the small `L`-torus into the `i`-th open `L`-cube of the `M`-torus. -/
def embTile (i : Tiles d.toNat L M) : V d L ↪ V d M where
  toFun u := fun j => (((i j).val * L + (u j).val : ℕ) : ZMod M)
  inj' u v h := by
    funext j
    have hj := congrFun h j
    have hu := tile_coord_add_lt (j := j) i (ZMod.val_lt (u j))
    have hv := tile_coord_add_lt (j := j) i (ZMod.val_lt (v j))
    have hval : (i j).val * L + (u j).val = (i j).val * L + (v j).val := by
      have h1 := congrArg ZMod.val hj
      rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h1
    exact ZMod.val_injective L (by omega)

omit [NeZero M] in
@[simp] lemma embTile_apply (i : Tiles d.toNat L M) (u : V d L) (j : Fin d.toNat) :
    embTile i u j = (((i j).val * L + (u j).val : ℕ) : ZMod M) := rfl

omit [NeZero M] in
lemma embTile_val (i : Tiles d.toNat L M) (u : V d L) (j : Fin d.toNat) :
    (embTile i u j).val = (i j).val * L + (u j).val :=
  ZMod.val_natCast_of_lt (tile_coord_add_lt i (ZMod.val_lt (u j)))

lemma image_embTile_eq_tile (h2 : 2 ≤ L) (hm : L + 2 ≤ M) (i : Tiles d.toNat L M) :
    (Finset.univ : SetOfSites d L).image (embTile i) =
      tile (d := d.toNat) (L := L) (M := M) i := by
  have hsub : (Finset.univ : SetOfSites d L).image (embTile i) ⊆
      tile (d := d.toNat) (L := L) (M := M) i := by
    intro w hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
    have hpt : embTile i u =
        TorusBox.cubePt (tileStart (d := d.toNat) (L := L) (M := M) i)
          (fun j => ((u j).val : ℤ)) := by
      funext j
      simp only [embTile_apply, TorusBox.cubePt, tileStart]
      push_cast
      ring
    rw [hpt]
    refine TorusBox.cubePt_mem h2 _ (TorusBox.mem_latBox_zero.mpr fun j => ?_)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast ZMod.val_lt (u j)⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (embTile i).injective, Finset.card_univ,
    card_site, tile_card h2 hm i]

lemma rawBondTJ_liftTile (J : ℝ) (i : Tiles d.toNat L M) (u v : V d L) (ψ : Vec d L) :
    compress (d := d) (rawBondTJ (d := d) J (embTile i u) (embTile i v))
        (liftEmb (embTile i) ψ) =
      liftEmb (embTile i) (compress (d := d) (rawBondTJ (d := d) J u v) ψ) := by
  have hraw : ∀ χ : Vec d L,
      rawBondTJ (d := d) J (embTile i u) (embTile i v) (liftEmb (embTile i) χ) =
        liftEmb (embTile i) (rawBondTJ (d := d) J u v χ) := by
    intro χ
    unfold rawBondTJ
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
      LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      singletOp_liftEmb, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    congr 2
    exact Finset.sum_congr rfl fun σ _ => create_annihilate_liftEmb (embTile i) (u, σ) (v, σ) χ
  unfold compress
  simp only [Module.End.mul_apply]
  rw [projectionOp_liftEmb, hraw, projectionOp_liftEmb]

lemma expect_rawBondTJ_liftTile (J : ℝ) (i : Tiles d.toNat L M) (u v : V d L) (ψ : Vec d L) :
    expect (compress (d := d) (rawBondTJ (d := d) J (embTile i u) (embTile i v)))
        (liftEmb (embTile i) ψ) =
      expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ := by
  unfold expect
  rw [rawBondTJ_liftTile, inner_liftEmb]

omit [NeZero M] in
/-- Adjacency inside `tile i` in `(ℤ / Mℤ)^d` implies adjacency on `(ℤ / Lℤ)^d`. -/
lemma adj_torusL_of_adj_embTile (_hm : L + 2 ≤ M) (i : Tiles d.toNat L M) {u v : V d L}
    (hadj : (torusGraph d.toNat M).Adj (embTile i u) (embTile i v)) :
    (torusGraph d.toNat L).Adj u v := by
  have huv : u ≠ v := fun h => hadj.1 (h ▸ rfl)
  refine ⟨huv, ?_⟩
  have hstep : ∀ (a b : V d L) (j : Fin d.toNat),
      embTile i b = embTile i a + Pi.single j 1 → b = a + Pi.single j 1 := by
    intro a b j h
    have hj := congrFun h j
    simp only [Pi.add_apply, Pi.single_eq_same] at hj
    have ha_lt := tile_coord_add_lt (j := j) i (ZMod.val_lt (a j))
    have hb_lt := tile_coord_add_lt (j := j) i (ZMod.val_lt (b j))
    have ha1_lt : (i j).val * L + (a j).val + 1 < M := by
      by_contra hge
      have heqM : (i j).val * L + (a j).val + 1 = M := by omega
      have hcast : (((i j).val * L + (b j).val : ℕ) : ZMod M) = 0 := by
        have h2 : (((i j).val * L + (a j).val : ℕ) : ZMod M) + 1 =
            (((i j).val * L + (a j).val + 1 : ℕ) : ZMod M) := by push_cast; ring
        rw [heqM, ZMod.natCast_self] at h2
        exact hj.trans h2
      have hval0 : (i j).val * L + (b j).val = 0 := by
        have h3 := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_zero] at h3
      have hi0 : (i j).val = 0 := by
        have hLp : 0 < L := NeZero.pos L
        by_contra hne0
        have : L ≤ (i j).val * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hne0)
        omega
      have : (a j).val < L := ZMod.val_lt (a j)
      omega
    have hval_j : (b j).val = (a j).val + 1 := by
      have h2 : (((i j).val * L + (b j).val : ℕ) : ZMod M) =
          (((i j).val * L + (a j).val + 1 : ℕ) : ZMod M) := by
        calc _ = (((i j).val * L + (a j).val : ℕ) : ZMod M) + 1 := hj
          _ = _ := by push_cast; ring
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha1_lt] at h3
      omega
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.add_apply, Pi.single_eq_same]
      calc b k = ((b k).val : ZMod L) := (ZMod.natCast_zmod_val (b k)).symm
        _ = (((a k).val + 1 : ℕ) : ZMod L) := by rw [hval_j]
        _ = a k + 1 := by push_cast; rw [ZMod.natCast_zmod_val]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero] at hk
      have h1 := congrArg ZMod.val hk
      rw [embTile_val, embTile_val] at h1
      exact ZMod.val_injective L (by omega)
  obtain ⟨j, hj | hj⟩ := hadj.2
  · exact ⟨j, Or.inl (hstep u v j hj)⟩
  · exact ⟨j, Or.inr (hstep v u j hj)⟩

omit [NeZero M] in
/-- Number of directed periodic wrap-around bonds on `(ℤ / Lℤ)^d` lost when embedding into `tile i`. -/
lemma count_wrap_bonds_le (hL : 4 ≤ L) (i : Tiles d.toNat L M) :
    (∑ u : V d L, ∑ v : V d L,
      if (torusGraph d.toNat L).Adj u v ∧
          ¬(torusGraph d.toNat M).Adj (embTile i u) (embTile i v)
      then (1 : ℝ) else 0) ≤
    2 * (d.toNat : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
  have hstep_if_lt : ∀ (a b : V d L) (j : Fin d.toNat),
      b = a + Pi.single j 1 → (a j).val + 1 < L →
        embTile i b = embTile i a + Pi.single j 1 := by
    intro a b j h ha
    have hbj : (b j).val = (a j).val + 1 := by
      rw [h, Pi.add_apply, Pi.single_eq_same]
      have h1 : a j + 1 = (((a j).val + 1 : ℕ) : ZMod L) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt ha]
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp only [embTile_apply, Pi.add_apply, Pi.single_eq_same, hbj]
      push_cast; ring
    · have hbk : b k = a k := by simp [h, Pi.single_eq_of_ne hkj]
      simp [embTile_apply, hbk, Pi.single_eq_of_ne hkj]
  let wrapPair (j : Fin d.toNat) (b : Bool) (u : V d L) : V d L :=
    if b then u + Pi.single j 1 else u - Pi.single j 1
  let badDom : Finset (Fin d.toNat × Bool × V d L) :=
    Finset.univ.filter fun t =>
      if t.2.1 then (t.2.2 t.1).val = L - 1 else (t.2.2 t.1).val = 0
  let badSet : Finset (V d L × V d L) :=
    Finset.univ.filter fun p =>
      (torusGraph d.toNat L).Adj p.1 p.2 ∧
        ¬(torusGraph d.toNat M).Adj (embTile i p.1) (embTile i p.2)
  have hsub : badSet ⊆ badDom.image (fun t => (t.2.2, wrapPair t.1 t.2.1 t.2.2)) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨hadj, hnot⟩ := (Finset.mem_filter.mp hp).2
    dsimp only at hadj hnot
    have hne_emb : embTile i u ≠ embTile i v := fun h => hadj.1 ((embTile i).injective h)
    obtain ⟨j, hj | hj⟩ := hadj.2
    · have hge : ¬((u j).val + 1 < L) := fun hlt =>
        hnot ⟨hne_emb, j, Or.inl (hstep_if_lt u v j hj hlt)⟩
      have huL : (u j).val = L - 1 := by have := ZMod.val_lt (u j); omega
      refine Finset.mem_image.mpr ⟨(j, true, u), ?_, by simp [wrapPair, hj]⟩
      simp [badDom, huL]
    · have hge : ¬((v j).val + 1 < L) := fun hlt =>
        hnot ⟨hne_emb, j, Or.inr (hstep_if_lt v u j hj hlt)⟩
      have hvL : (v j).val = L - 1 := by have := ZMod.val_lt (v j); omega
      have hu0 : (u j).val = 0 := by
        rw [hj, Pi.add_apply, Pi.single_eq_same]
        have h1 : v j + 1 = (((v j).val + 1 : ℕ) : ZMod L) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have h2 : (v j).val + 1 = L := by omega
        rw [h1, h2, ZMod.natCast_self, ZMod.val_zero]
      have hu0' : u j = 0 := by
        rw [← ZMod.natCast_zmod_val (u j), hu0, Nat.cast_zero]
      refine Finset.mem_image.mpr ⟨(j, false, u), ?_, ?_⟩
      · simp [badDom, hu0']
      · simp [wrapPair, hj]
  have hslice_card : ∀ (j : Fin d.toNat) (c : ZMod L),
      (Finset.univ.filter fun u : V d L => u j = c).card = L ^ (d.toNat - 1) := by
    intro j c
    rw [← Fintype.card_coe]
    let e : {u : V d L // u ∈ Finset.univ.filter fun u : V d L => u j = c} ≃
        ({k : Fin d.toNat // k ≠ j} → ZMod L) :=
      { toFun := fun u k => u.1 k.1
        invFun := fun g => ⟨fun k => if h : k = j then c else g ⟨k, h⟩, by simp⟩
        left_inv := fun u => by
          ext k; by_cases h : k = j
          · subst h; simp [(Finset.mem_filter.mp u.2).2]
          · simp [h]
        right_inv := fun g => by ext k; simp [k.2] }
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hdom_card : badDom.card ≤ 2 * d.toNat * L ^ (d.toNat - 1) := by
    have heq : badDom.card =
        ∑ j : Fin d.toNat, ∑ b : Bool,
          (Finset.univ.filter fun u : V d L =>
            if b then (u j).val = L - 1 else (u j).val = 0).card := by
      simp only [badDom, Finset.card_filter, Fintype.sum_prod_type]
    rw [heq]
    have hinner : ∀ (j : Fin d.toNat) (b : Bool),
        (Finset.univ.filter fun u : V d L =>
          if b then (u j).val = L - 1 else (u j).val = 0).card ≤ L ^ (d.toNat - 1) := by
      intro j b
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        have hf : (Finset.univ.filter fun u : V d L => (u j).val = 0) =
            Finset.univ.filter fun u : V d L => u j = 0 := by
          ext u; simp [ZMod.val_eq_zero]
        rw [hf, hslice_card j 0]
      · simp only [ite_true]
        have hf : (Finset.univ.filter fun u : V d L => (u j).val = L - 1) ⊆
            Finset.univ.filter fun u : V d L => u j = ((L - 1 : ℕ) : ZMod L) := by
          intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← ZMod.natCast_zmod_val (u j), h1]
        exact (Finset.card_le_card hf).trans (hslice_card j _).le
    calc ∑ j : Fin d.toNat, ∑ b : Bool, _
        ≤ ∑ _j : Fin d.toNat, ∑ _b : Bool, L ^ (d.toNat - 1) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => hinner j b
      _ = 2 * d.toNat * L ^ (d.toNat - 1) := by simp; ring
  have hsum_eq : (∑ u : V d L, ∑ v : V d L,
      if (torusGraph d.toNat L).Adj u v ∧
          ¬(torusGraph d.toNat M).Adj (embTile i u) (embTile i v)
      then (1 : ℝ) else 0) = (badSet.card : ℝ) := by
    simp only [badSet, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp
  rw [hsum_eq]
  have hle_nat : badSet.card ≤ 2 * d.toNat * L ^ (d.toNat - 1) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hdom_card)
  have hcast : (badSet.card : ℝ) ≤ ((2 * d.toNat * L ^ (d.toNat - 1) : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  push_cast at hcast
  exact hcast

/-! ### `innerBox` and `localTerm` correspondence -/

def innerBox (r : ℕ) : SetOfSites d L :=
  Finset.univ.filter fun u : V d L => ∀ j : Fin d.toNat, r ≤ (u j).val ∧ (u j).val + r < L

def tileInner (r : ℕ) (i : Tiles d.toNat L M) : SetOfSites d M :=
  (innerBox (d := d) (L := L) r).image (embTile i)

lemma card_innerBox {r : ℕ} (hLr : 2 * r < L) :
    (innerBox (d := d) (L := L) r).card = (L - 2 * r) ^ d.toNat := by
  let seg : Finset (ZMod L) := (Finset.range (L - 2 * r)).image fun k => ((k + r : ℕ) : ZMod L)
  have hseg_inj : Set.InjOn (fun k : ℕ => ((k + r : ℕ) : ZMod L)) (Finset.range (L - 2 * r)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hlt₁ : k₁ + r < L := by have := Finset.mem_range.mp hk₁; omega
    have hlt₂ : k₂ + r < L := by have := Finset.mem_range.mp hk₂; omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    omega
  have hseg_card : seg.card = L - 2 * r := by
    rw [Finset.card_image_of_injOn hseg_inj, Finset.card_range]
  have heq : innerBox (d := d) (L := L) r = Fintype.piFinset (fun _ : Fin d.toNat => seg) := by
    ext u
    rw [innerBox, Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, seg, Finset.mem_image, Finset.mem_range]
    refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨k, hk, hu⟩ => ?_⟩
    · refine ⟨(u j).val - r, by omega, ?_⟩
      rw [Nat.sub_add_cancel h1, ZMod.natCast_zmod_val]
    · have hlt : k + r < L := by omega
      rw [← hu, ZMod.val_natCast_of_lt hlt]
      omega
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hseg_card]

lemma card_innerBox_compl_le {r : ℕ} (hLr : 2 * r < L) :
    (((innerBox (d := d) (L := L) r)ᶜ).card : ℝ) ≤
      2 * (d.toNat : ℝ) * (r : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
  have hsub : innerBox (d := d) (L := L) r ⊆ Finset.univ := Finset.subset_univ _
  have hc : ((innerBox (d := d) (L := L) r)ᶜ).card = L ^ d.toNat - (L - 2 * r) ^ d.toNat := by
    rw [Finset.card_compl, card_site, card_innerBox hLr]
  have hle_pow : (L - 2 * r) ^ d.toNat ≤ L ^ d.toNat := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  rw [hc, Nat.cast_sub hle_pow]
  have h2r : 2 * r ≤ L := by omega
  cases d with
  | d2 =>
    simp only [Dim.toNat, Nat.cast_pow, Nat.cast_sub h2r]
    push_cast
    nlinarith
  | d3 =>
    simp only [Dim.toNat, Nat.cast_pow, Nat.cast_sub h2r]
    push_cast
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hLrR : 2 * (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2r
    have hcub : 0 ≤ (r : ℝ) ^ 2 * (3 * (L : ℝ) - 2 * (r : ℝ)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hid : (L : ℝ) ^ 3 - ((L : ℝ) - 2 * (r : ℝ)) ^ 3 =
        2 * 3 * (r : ℝ) * (L : ℝ) ^ 2 - 4 * ((r : ℝ) ^ 2 * (3 * (L : ℝ) - 2 * (r : ℝ))) := by
      ring
    linarith

private lemma place_inj_on_shape {N : ℕ} [NeZero N] {r : ℕ} (hNr : 2 * r < N)
    {sh : Shape d} (hdiam : ∀ a ∈ sh.sites, ∀ b ∈ sh.sites, ∀ j, |a j - b j| ≤ (r : ℤ))
    (x : V d N) :
    Set.InjOn (place (d := d) (L := N) x) (sh.sites : Set (Offset d)) := by
  intro a ha b hb heq
  funext j
  have hj := congrFun heq j
  simp only [place] at hj
  have h0 : ((a j - b j : ℤ) : ZMod N) = 0 := by
    push_cast
    linear_combination hj
  have hdvd : (N : ℤ) ∣ (a j - b j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have habs : |a j - b j| < (N : ℤ) :=
    lt_of_le_of_lt (hdiam a ha b hb j) (by exact_mod_cast (by omega : r < N))
  have hzero := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

private lemma place_correspond {r : ℕ} (i : Tiles d.toNat L M)
    {u₀ : V d L} (hu₀ : u₀ ∈ innerBox (d := d) (L := L) r)
    {sh : Shape d} (hdiam : ∀ a ∈ sh.sites, ∀ b ∈ sh.sites, ∀ j, |a j - b j| ≤ (r : ℤ))
    {a₀ : Offset d} (ha₀ : a₀ ∈ sh.sites) :
    let xL : V d L := fun j => u₀ j - (a₀ j : ZMod L)
    let xM : V d M := fun j => embTile i u₀ j - (a₀ j : ZMod M)
    ∀ a ∈ sh.sites, place (d := d) (L := M) xM a = embTile i (place (d := d) (L := L) xL a) := by
  intro xL xM a ha
  funext j
  obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hu₀).2 j
  have hbd := abs_le.mp (hdiam a ha a₀ ha₀ j)
  set δ : ℤ := a j - a₀ j
  have hge0 : 0 ≤ ((u₀ j).val : ℤ) + δ := by omega
  have hltL : ((u₀ j).val : ℤ) + δ < (L : ℤ) := by omega
  let k : ℕ := (((u₀ j).val : ℤ) + δ).toNat
  have hkZ : (k : ℤ) = ((u₀ j).val : ℤ) + δ := Int.toNat_of_nonneg hge0
  have hkL : k < L := by omega
  have hplaceL : place (d := d) (L := L) xL a j = (k : ZMod L) := by
    calc place (d := d) (L := L) xL a j
        = u₀ j + ((a j - a₀ j : ℤ) : ZMod L) := by simp [place, xL]; ring
      _ = (((u₀ j).val : ℤ) : ZMod L) + (δ : ZMod L) := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      _ = ((k : ℤ) : ZMod L) := by rw [← Int.cast_add, ← hkZ]
      _ = (k : ZMod L) := Int.cast_natCast k
  have hvalL : (place (d := d) (L := L) xL a j).val = k := by
    rw [hplaceL, ZMod.val_natCast_of_lt hkL]
  have hδM : (δ : ZMod M) = (k : ZMod M) - ((u₀ j).val : ZMod M) := by
    have h1 : δ = (k : ℤ) - ((u₀ j).val : ℤ) := by omega
    rw [h1, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  calc place (d := d) (L := M) xM a j
      = embTile i u₀ j + (δ : ZMod M) := by simp [place, xM, δ]; ring
    _ = (((i j).val * L + (u₀ j).val : ℕ) : ZMod M) + ((k : ZMod M) - ((u₀ j).val : ZMod M)) := by
        rw [embTile_apply, hδM]
    _ = (((i j).val * L + k : ℕ) : ZMod M) := by push_cast; ring
    _ = embTile i (place (d := d) (L := L) xL a) j := by
        rw [embTile_apply, hvalL]

/-- If `S'` meets `tileInner Z.range i` and `Z.term S' ≠ 0`, then `S' ⊆ tile i`
and `S' = S.image (embTile i)` for a unique `S` meeting `innerBox Z.range`. -/
lemma term_subset_tile_of_not_disjoint_tileInner
    {Z : Perturbation d} {J C₀ ε : ℝ} (hA : Z.Admissible J C₀ ε)
    (h2 : 2 ≤ L) (hm : L + 2 ≤ M)
    (i : Tiles d.toNat L M) {S' : SetOfSites d M}
    (hnd : ¬Disjoint S' (tileInner (d := d) (L := L) Z.range i))
    (hne : Z.term S' ≠ 0) :
    S' ⊆ tile (d := d.toNat) (L := L) (M := M) i ∧
      ∃ S : SetOfSites d L, ¬Disjoint S (innerBox (d := d) (L := L) Z.range) ∧
        S.image (embTile i) = S' := by
  have hex_sh : ∃ sh ∈ Z.short ++ Z.tail, ∃ xM : V d M,
      sh.sites.image (place (d := d) (L := M) xM) = S' := by
    by_contra hall
    push Not at hall
    have hzero_rec : ∀ (P : Recipe d), (∀ sh ∈ P, sh ∈ Z.short ++ Z.tail) →
        localTerm P S' = 0 := by
      intro P hP
      unfold localTerm
      induction P with
      | nil => simp
      | cons sh rest ih =>
        rw [List.map_cons, List.sum_cons,
          Finset.sum_eq_zero fun x _ => ite_eq_right (hall sh (hP sh (by simp)) x),
          ih (fun s hs => hP s (by simp [hs])), add_zero]
    have h1 : localTerm Z.short S' = 0 := hzero_rec Z.short (fun _ h => List.mem_append_left _ h)
    have h2' : localTerm Z.tail S' = 0 := hzero_rec Z.tail (fun _ h => List.mem_append_right _ h)
    apply hne
    simp [Perturbation.term, Perturbation.first, Perturbation.rest, compress, h1, h2']
  obtain ⟨sh, hsh_mem, xM, hxM⟩ := hex_sh
  have hdiam := (hA.2.1 sh hsh_mem).2
  obtain ⟨w, hwS', hwIn⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hwIn
  rw [← hxM] at hwS'
  obtain ⟨a₀, ha₀, hplace_a₀⟩ := Finset.mem_image.mp hwS'
  have hxM_eq : xM = fun j => embTile i u₀ j - (a₀ j : ZMod M) := by
    funext j
    have hj := congrFun hplace_a₀ j
    simp only [place] at hj
    exact eq_sub_of_add_eq hj
  let xL : V d L := fun j => u₀ j - (a₀ j : ZMod L)
  have hcorr : ∀ a ∈ sh.sites,
      place (d := d) (L := M) xM a = embTile i (place (d := d) (L := L) xL a) := by
    rw [hxM_eq]
    exact place_correspond i hu₀ hdiam ha₀
  let S : SetOfSites d L := sh.sites.image (place (d := d) (L := L) xL)
  have hS_img : S.image (embTile i) = S' := by
    rw [← hxM]
    dsimp only [S]
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => (hcorr a ha).symm
  have hu₀S : u₀ ∈ S := by
    refine Finset.mem_image.mpr ⟨a₀, ha₀, ?_⟩
    funext j; simp [place, xL]
  have hS'_sub : S' ⊆ tile (d := d.toNat) (L := L) (M := M) i := by
    rw [← hS_img, ← image_embTile_eq_tile h2 hm i]
    exact Finset.image_subset_image (Finset.subset_univ S)
  exact ⟨hS'_sub, S, Finset.not_disjoint_iff.mpr ⟨u₀, hu₀S, hu₀⟩, hS_img⟩

private lemma realize_liftTile (i : Tiles d.toNat L M) {T : Finset (Offset d)}
    (xL : V d L) (xM : V d M)
    (hcorr : ∀ a ∈ T, place (d := d) (L := M) xM a = embTile i (place (d := d) (L := L) xL a))
    (P : PolynomialOn d T) (ψ : Vec d L) :
    realize (d := d) xM P (liftEmb (embTile i) ψ) =
      liftEmb (embTile i) (realize (d := d) xL P ψ) := by
  unfold realize
  dsimp only
  induction P with
  | nil => simp
  | cons term rest ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, ih]
    congr 2
    clear ih
    induction term.2 with
    | nil => simp
    | cons ij words ihw =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ihw]
      rw [hcorr ij.1.1.val ij.1.1.property, hcorr ij.2.1.val ij.2.1.property]
      exact create_annihilate_liftEmb (embTile i)
        (place (d := d) xL ij.1.1.val, ij.1.2) (place (d := d) xL ij.2.1.val, ij.2.2) _

/-- Exact covariance of `Z.term S` under `liftEmb (embTile i)` for every `S` meeting
`innerBox Z.range`. -/
theorem expect_term_liftTile {Z : Perturbation d} {J C₀ ε : ℝ}
    (hA : Z.Admissible J C₀ ε) (hLr : 2 * Z.range < L) (hm : L + 2 ≤ M)
    (i : Tiles d.toNat L M) {S : SetOfSites d L}
    (hnd : ¬Disjoint S (innerBox (d := d) (L := L) Z.range)) (ψ : Vec d L) :
    expect (Z.term (S.image (embTile i))) (liftEmb (embTile i) ψ) =
      expect (Z.term S) ψ := by
  have hMr : 2 * Z.range < M := by omega
  obtain ⟨u₀, hu₀S, hu₀⟩ := Finset.not_disjoint_iff.mp hnd
  have hsh_sum : ∀ (sh : Shape d), sh ∈ Z.short ++ Z.tail →
      ∀ χ : Vec d L,
      (∑ xM : V d M, if sh.sites.image (place (d := d) xM) = S.image (embTile i) then
          realize (d := d) xM sh.words else 0) (liftEmb (embTile i) χ) =
      liftEmb (embTile i)
        ((∑ xL : V d L, if sh.sites.image (place (d := d) xL) = S then
            realize (d := d) xL sh.words else 0) χ) := by
    intro sh hsh χ
    have hdiam := (hA.2.1 sh hsh).2
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    let DomL := Finset.univ.filter fun xL : V d L => sh.sites.image (place (d := d) xL) = S
    let DomM := Finset.univ.filter fun xM : V d M =>
      sh.sites.image (place (d := d) xM) = S.image (embTile i)
    have hsumL : ∑ xL : V d L,
          liftEmb (embTile i) ((if sh.sites.image (place (d := d) xL) = S then
            realize (d := d) xL sh.words else 0) χ) =
        ∑ xL ∈ DomL, liftEmb (embTile i) (realize (d := d) xL sh.words χ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xL _ => ?_
      split_ifs <;> simp
    have hsumM : ∑ xM : V d M,
          (if sh.sites.image (place (d := d) xM) = S.image (embTile i) then
            realize (d := d) xM sh.words else 0) (liftEmb (embTile i) χ) =
        ∑ xM ∈ DomM, realize (d := d) xM sh.words (liftEmb (embTile i) χ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xM _ => ?_
      split_ifs <;> simp
    rw [hsumM, hsumL]
    symm
    -- Define the bijection `xL ↦ xM` via the unique `a₀ ∈ sh.sites` with `place xL a₀ = u₀`
    have hex_a₀ : ∀ xL ∈ DomL, ∃ a₀ ∈ sh.sites, place (d := d) xL a₀ = u₀ := by
      intro xL hxL
      have hS := (Finset.mem_filter.mp hxL).2
      rw [← hS] at hu₀S
      exact Finset.mem_image.mp hu₀S
    let mapX : (xL : V d L) → xL ∈ DomL → V d M := fun xL hxL =>
      let a₀ := Classical.choose (hex_a₀ xL hxL)
      fun j => embTile i u₀ j - (a₀ j : ZMod M)
    have hmapX_corr : ∀ (xL : V d L) (hxL : xL ∈ DomL),
        ∀ a ∈ sh.sites, place (d := d) (L := M) (mapX xL hxL) a =
          embTile i (place (d := d) (L := L) xL a) := by
      intro xL hxL
      have hspec := Classical.choose_spec (hex_a₀ xL hxL)
      set a₀ := Classical.choose (hex_a₀ xL hxL)
      change a₀ ∈ sh.sites ∧ place (d := d) xL a₀ = u₀ at hspec
      obtain ⟨ha₀, hplace₀⟩ := hspec
      have hxL_eq : xL = fun j => u₀ j - (a₀ j : ZMod L) := by
        funext j
        have hj := congrFun hplace₀ j
        simp only [place] at hj
        exact eq_sub_of_add_eq hj
      have hc : ∀ a ∈ sh.sites, place (d := d) (L := M) (mapX xL hxL) a =
          embTile i (place (d := d) (L := L) (fun j => u₀ j - (a₀ j : ZMod L)) a) :=
        place_correspond i hu₀ hdiam ha₀
      rwa [← hxL_eq] at hc
    refine Finset.sum_bij mapX ?_ ?_ ?_ ?_
    · intro xL hxL
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hS := (Finset.mem_filter.mp hxL).2
      rw [← hS, Finset.image_image]
      exact Finset.image_congr fun a ha => hmapX_corr xL hxL a ha
    · intro x₁ hx₁ x₂ hx₂ heq
      have hspec₁ := Classical.choose_spec (hex_a₀ x₁ hx₁)
      set a₁ := Classical.choose (hex_a₀ x₁ hx₁)
      change a₁ ∈ sh.sites ∧ place (d := d) x₁ a₁ = u₀ at hspec₁
      obtain ⟨ha₁, hp₁⟩ := hspec₁
      have hspec₂ := Classical.choose_spec (hex_a₀ x₂ hx₂)
      set a₂ := Classical.choose (hex_a₀ x₂ hx₂)
      change a₂ ∈ sh.sites ∧ place (d := d) x₂ a₂ = u₀ at hspec₂
      obtain ⟨ha₂, hp₂⟩ := hspec₂
      have hplaceM : place (d := d) (L := M) (mapX x₁ hx₁) a₁ =
          place (d := d) (L := M) (mapX x₁ hx₁) a₂ := by
        rw [hmapX_corr x₁ hx₁ a₁ ha₁, hp₁]
        rw [heq, hmapX_corr x₂ hx₂ a₂ ha₂, hp₂]
      have ha12 : a₁ = a₂ := place_inj_on_shape hMr hdiam (mapX x₁ hx₁) ha₁ ha₂ hplaceM
      rw [ha12] at hp₁
      funext j
      have hj1 := congrFun hp₁ j
      have hj2 := congrFun hp₂ j
      simp only [place] at hj1 hj2
      rw [eq_sub_of_add_eq hj1, eq_sub_of_add_eq hj2]
    · intro xM hxM
      have hSM := (Finset.mem_filter.mp hxM).2
      have hu₀M : embTile i u₀ ∈ sh.sites.image (place (d := d) xM) := by
        rw [hSM]; exact Finset.mem_image_of_mem _ hu₀S
      obtain ⟨b₀, hb₀, hpb₀⟩ := Finset.mem_image.mp hu₀M
      let xL : V d L := fun j => u₀ j - (b₀ j : ZMod L)
      have hxM_eq : xM = fun j => embTile i u₀ j - (b₀ j : ZMod M) := by
        funext j
        have hj := congrFun hpb₀ j
        simp only [place] at hj
        exact eq_sub_of_add_eq hj
      have hcorr_b₀ : ∀ a ∈ sh.sites,
          place (d := d) (L := M) xM a = embTile i (place (d := d) (L := L) xL a) := by
        rw [hxM_eq]
        exact place_correspond i hu₀ hdiam hb₀
      have hxL_mem : xL ∈ DomL := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Finset.image_injective (embTile i).injective
        rw [← hSM, Finset.image_image]
        exact Finset.image_congr fun a ha => (hcorr_b₀ a ha).symm
      refine ⟨xL, hxL_mem, ?_⟩
      have hspec := Classical.choose_spec (hex_a₀ xL hxL_mem)
      set a₀ := Classical.choose (hex_a₀ xL hxL_mem)
      change a₀ ∈ sh.sites ∧ place (d := d) xL a₀ = u₀ at hspec
      obtain ⟨ha₀, hpa₀⟩ := hspec
      have hpb_L : place (d := d) xL b₀ = u₀ := by funext j; simp [place, xL]
      have hab : a₀ = b₀ :=
        place_inj_on_shape hLr hdiam xL ha₀ hb₀ (hpa₀.trans hpb_L.symm)
      funext j
      change embTile i u₀ j - (a₀ j : ZMod M) = xM j
      rw [hab, hxM_eq]
    · intro xL hxL
      exact (realize_liftTile i xL (mapX xL hxL) (hmapX_corr xL hxL) sh.words χ).symm
  have hrec : ∀ (P : Recipe d), (∀ sh ∈ P, sh ∈ Z.short ++ Z.tail) →
      ∀ χ : Vec d L,
      localTerm P (S.image (embTile i)) (liftEmb (embTile i) χ) =
        liftEmb (embTile i) (localTerm P S χ) := by
    intro P hP χ
    unfold localTerm
    induction P with
    | nil => simp
    | cons sh rest ih =>
      simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add,
        hsh_sum sh (hP sh (by simp)) χ, ih (fun s hs => hP s (by simp [hs]))]
  have hterm_eq : Z.term (S.image (embTile i)) (liftEmb (embTile i) ψ) =
      liftEmb (embTile i) (Z.term S ψ) := by
    unfold Perturbation.term Perturbation.first Perturbation.rest compress
    simp only [LinearMap.add_apply, Module.End.mul_apply, projectionOp_liftEmb,
      hrec Z.short (fun _ h => List.mem_append_left _ h),
      hrec Z.tail (fun _ h => List.mem_append_right _ h), map_add]
  unfold expect
  rw [hterm_eq, inner_liftEmb]

end TileGeometry

/-! ### Two-population box packing for `rawZ` -/

def zSurfCost (d : Dim) (Z : Perturbation d) (J C₀ ε : ℝ) : ℝ :=
  2 * (d.toNat : ℝ) * (2 + 7 * J) +
    4 * (d.toNat : ℝ) * (Z.range : ℝ) * (shortFactor d C₀ + ε) * J

def zRestCost (d : Dim) (J C₀ ε : ℝ) : ℝ :=
  (shortFactor d C₀ + ε) * J

lemma zSurfCost_nonneg (d : Dim) (Z : Perturbation d) {J C₀ ε : ℝ}
    (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ zSurfCost d Z J C₀ ε := by
  have hsf : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  unfold zSurfCost
  positivity

lemma zRestCost_nonneg (d : Dim) {J C₀ ε : ℝ}
    (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ zRestCost d J C₀ ε := by
  have hsf : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  unfold zRestCost
  positivity

section TwoPopPacking

variable {d : Dim} {Z : Perturbation d} {J C₀ ε : ℝ}

lemma eps_nonneg_of_admissible {L : ℕ} [NeZero L]
    (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L) (ht : IsEvenTorusSize L) (hj : 0 < J) :
    0 ≤ ε := by
  have htm := tail_moment hA hL ht (0 : V d L)
  have hnn : 0 ≤ ∑ S : SetOfSites d L,
      if (0 : V d L) ∈ S then onorm (d := d) (Z.rest S) else 0 :=
    Finset.sum_nonneg fun S _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  exact nonneg_of_mul_nonneg_left (hnn.trans htm) hj

private lemma exists_packed_trial {L M : ℕ} [NeZero L] [NeZero M]
    (h2 : 2 ≤ L) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (k : Tiles d.toNat L M → ℕ)
    (ψTile : Tiles d.toNat L M → Vec d L)
    (hψTile_mem : ∀ i, ψTile i ∈ sectorP d L (k i))
    (hψTile_norm : ∀ i, ‖ψTile i‖ = 1)
    {m r_elec : ℕ}
    (hr_tot : (∑ i ∈ I, (L ^ d.toNat - k i)) + r_elec = M ^ d.toNat - m)
    (hr_le_R : r_elec ≤
      (Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M))).card) :
    ∃ Ψ : Vec d M,
      Ψ ∈ sectorP d M m ∧
      ‖Ψ‖ = 1 ∧
      (∀ i ∈ I, FixedCountIn (tile (d := d.toNat) (L := L) (M := M) i)
        (L ^ d.toNat - k i) Ψ) ∧
      (∀ i ∈ I, ∀ S' : SetOfSites d M,
        S' ⊆ tile (d := d.toNat) (L := L) (M := M) i →
        ∀ A : Op d M, LocalOn S' A →
          expect (compress (d := d) A) Ψ =
            expect (compress (d := d) A) (liftEmb (embTile i) (ψTile i))) ∧
      (∀ u v : V d M, u ≠ v →
        u ∈ Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M)) →
        v ∈ Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M)) →
        expect (compress (d := d) (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ))) Ψ = 0) := by
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  have hTtile_eq : ∀ i, Ttile i = (Finset.univ : SetOfSites d L).image (embTile i) :=
    fun i => (image_embTile_eq_tile h2 hbig i).symm
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  obtain ⟨E_rest, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hr_le_R
  let S_rest : Occupation d M := E_rest ×ˢ ({(0 : Fin 2)} : Finset (Fin 2))
  let ψ_rest : Vec d M := EuclideanSpace.single S_rest (1 : ℂ)
  have hS_rest_card : S_rest.card = r_elec := by simp [S_rest, hE_card]
  have hS_rest_nd : NoDouble S_rest := fun x hx => by
    have : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Finset (Fin 2)) := (Finset.mem_product.mp hx.2).2
    simp at this
  have hrest_supp : SuppSites Rset ψ_rest := by
    intro X hX p hp
    have hEq : X = S_rest := by by_contra hne; simp [ψ_rest, hne] at hX
    rw [hEq] at hp
    exact hE_sub (Finset.mem_product.mp hp).1
  have hrest_proj : ψ_rest ∈ projectedSpace (V d M) := by
    intro X hnd
    have hne : X ≠ S_rest := fun h => hnd (h ▸ hS_rest_nd)
    simp [ψ_rest, hne]
  have hrest_elec : ψ_rest ∈ electronSector (V d M × Fin 2) r_elec := by
    intro X hc'
    have hne : X ≠ S_rest := fun h => hc' (h ▸ hS_rest_card)
    simp [ψ_rest, hne]
  have hrest_norm : ‖ψ_rest‖ = 1 := by simp [ψ_rest]
  have hrest_hop0 : ∀ u v : V d M, u ≠ v →
      expect (compress (d := d) (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ))) ψ_rest = 0 := by
    intro u v huv
    unfold expect compress
    rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hrest_proj,
      PiLp.inner_apply, Finset.sum_eq_single S_rest]
    · change (⟪ψ_rest S_rest, if NoDouble S_rest then _ else 0⟫_ℂ).re = 0
      rw [ite_eq_left hS_rest_nd, LinearMap.neg_apply, PiLp.neg_apply, end_sum_apply]
      suffices h0 : ∀ σ : Fin 2, (create (u, σ) * annihilate (v, σ)) ψ_rest S_rest = 0 by
        rw [Finset.sum_eq_zero fun σ _ => h0 σ, neg_zero, inner_zero_right, Complex.zero_re]
      intro σ
      have hne : ((u, σ) : V d M × Fin 2) ≠ (v, σ) := fun h => huv (Prod.ext_iff.mp h).1
      rw [create_annihilate_apply hne]
      by_cases hc' : (u, σ) ∈ S_rest ∧ (v, σ) ∉ S_rest
      · rw [ite_eq_left hc']
        have hneS : hopTo (v, σ) (u, σ) S_rest ≠ S_rest := by
          intro he
          have hnot : (u, σ) ∉ hopTo (v, σ) (u, σ) S_rest := notMem_hopTo hne.symm S_rest
          exact hnot (he.symm ▸ hc'.1)
        simp [ψ_rest, hneS]
      · simp [hc']
    · intro X _ hne; simp [ψ_rest, hne]
    · simp
  have hex_pack : ∀ J_sub : Finset (Tiles d.toNat L M), J_sub ⊆ I →
      ∃ Ψ : Vec d M,
        SuppSites (Rset ∪ J_sub.biUnion Ttile) Ψ ∧
        Ψ ∈ projectedSpace (V d M) ∧
        Ψ ∈ electronSector (V d M × Fin 2) ((∑ i ∈ J_sub, (L ^ d.toNat - k i)) + r_elec) ∧
        ‖Ψ‖ = 1 ∧
        (∀ i ∈ J_sub, FixedCountIn (Ttile i) (L ^ d.toNat - k i) Ψ) ∧
        (∀ i ∈ J_sub, ∀ S' : SetOfSites d M, S' ⊆ Ttile i → ∀ A : Op d M, LocalOn S' A →
          expect (compress (d := d) A) Ψ =
            expect (compress (d := d) A) (liftEmb (embTile i) (ψTile i))) ∧
        (∀ S' : SetOfSites d M, S' ⊆ Rset → ∀ A : Op d M, LocalOn S' A →
          expect (compress (d := d) A) Ψ = expect (compress (d := d) A) ψ_rest) := by
    intro J_sub
    induction J_sub using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨ψ_rest, by simpa using hrest_supp, hrest_proj, by simpa using hrest_elec,
        hrest_norm, by simp, by simp, fun _ _ _ _ => rfl⟩
    | @insert i₀ J_sub hi₀ ih =>
      intro hJ_sub
      have hi₀_I : i₀ ∈ I := hJ_sub (Finset.mem_insert_self i₀ J_sub)
      have hJ_I : J_sub ⊆ I := fun j hj => hJ_sub (Finset.mem_insert_of_mem hj)
      obtain ⟨Ψ₀, hsupp₀, hproj₀, helec₀, hnorm₀, hfix₀, hexp_tile₀, hexp_rest₀⟩ := ih hJ_I
      let φ₀ : Vec d M := liftEmb (embTile i₀) (ψTile i₀)
      have hφ_supp : SuppSites (Ttile i₀) φ₀ := by
        rw [hTtile_eq i₀]
        exact liftEmb_suppSites (embTile i₀) (ψTile i₀)
      have hφ_proj : φ₀ ∈ projectedSpace (V d M) :=
        liftEmb_mem_projectedSpace (embTile i₀) (hψTile_mem i₀).1
      have hφ_elec : φ₀ ∈ electronSector (V d M × Fin 2) (L ^ d.toNat - k i₀) := by
        have he1 := (hψTile_mem i₀).2
        change ψTile i₀ ∈ electronSector _ (L ^ d.toNat - k i₀) at he1
        exact liftEmb_mem_electronSector (embTile i₀) he1
      have hφ_norm : ‖φ₀‖ = 1 := (norm_liftEmb (embTile i₀) (ψTile i₀)).trans (hψTile_norm i₀)
      have hdisj_R : Disjoint Rset (Ttile i₀) := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨i₀, hi₀_I, hxT⟩)
      have hdisj_J : ∀ j ∈ J_sub, Disjoint (Ttile j) (Ttile i₀) := fun j hj =>
        tiles_disjoint d.toNat h2 (Set.mem_univ j) (Set.mem_univ i₀) (fun he => hi₀ (he ▸ hj))
      have hdisj_bi : Disjoint (J_sub.biUnion Ttile) (Ttile i₀) :=
        Finset.disjoint_left.mpr fun x hx hx0 => by
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
          exact Finset.disjoint_left.mp (hdisj_J j hj) hxj hx0
      have hdisj_rest : Disjoint (Rset ∪ J_sub.biUnion Ttile) (Ttile i₀) :=
        Finset.disjoint_union_left.mpr ⟨hdisj_R, hdisj_bi⟩
      have hsupp₀_compl : SuppSites (Ttile i₀)ᶜ Ψ₀ := hsupp₀.to_compl hdisj_rest
      let Ψ := fockJoin (Ttile i₀) φ₀ Ψ₀
      refine ⟨Ψ, ?_, fockJoin_mem_projectedSpace _ hφ_proj hproj₀, ?_, ?_, ?_, ?_, ?_⟩
      · have hs := fockJoin_suppSites (B := Ttile i₀) (ψ₁ := φ₀) hsupp₀
        refine hs.mono ?_
        intro x hx
        simp only [Finset.biUnion_insert, Finset.mem_union] at hx ⊢
        tauto
      · rw [Finset.sum_insert hi₀, add_assoc]
        exact fockJoin_mem_electronSector _ hφ_elec helec₀
      · rw [norm_fockJoin _ hφ_supp hsupp₀_compl, hφ_norm, hnorm₀, mul_one]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiJ
        · exact fockJoin_fixedCount_self hφ_elec
        · exact fockJoin_fixedCount_other (hdisj_J i hiJ) (hfix₀ i hiJ)
      · intro i hi S' hS' A hLA
        rcases Finset.mem_insert.mp hi with rfl | hiJ
        · have he1 := expect_compress_fockJoin_left hS' hLA hφ_supp hsupp₀_compl hproj₀
          rw [hnorm₀, one_pow, mul_one] at he1
          exact he1
        · have hdS' : Disjoint S' (Ttile i₀) := (hdisj_J i hiJ).mono_left hS'
          have he2 := expect_compress_fockJoin_right hdS' hLA hφ_supp hsupp₀_compl hφ_proj
          rw [hφ_norm, one_pow, one_mul] at he2
          exact he2.trans (hexp_tile₀ i hiJ S' hS' A hLA)
      · intro S' hS' A hLA
        have hdS' : Disjoint S' (Ttile i₀) := hdisj_R.mono_left hS'
        have he2 := expect_compress_fockJoin_right hdS' hLA hφ_supp hsupp₀_compl hφ_proj
        rw [hφ_norm, one_pow, one_mul] at he2
        exact he2.trans (hexp_rest₀ S' hS' A hLA)
  obtain ⟨Ψ, _, hΨ_proj, hΨ_elec, hΨ_norm, hΨ_fix, hΨ_tile, hΨ_rest⟩ :=
    hex_pack I (Finset.Subset.refl I)
  rw [hr_tot] at hΨ_elec
  refine ⟨Ψ, ⟨hΨ_proj, hΨ_elec⟩, hΨ_norm, hΨ_fix, hΨ_tile, ?_⟩
  intro u v huv huR hvR
  have hsubR : ({u, v} : SetOfSites d M) ⊆ Rset := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzv
    · exact huR
    · rw [Finset.mem_singleton.mp hzv]; exact hvR
  have hLhop : LocalOn ({u, v} : SetOfSites d M)
      (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) :=
    .neg (LocalOn.finset_sum _ _ fun σ _ => .gen (by simp) (by simp))
  rw [hΨ_rest {u, v} hsubR _ hLhop]
  exact hrest_hop0 u v huv

private lemma expect_tJOp_packed_le {L M : ℕ} [NeZero L] [NeZero M]
    (hj : 0 < J) (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (k : Tiles d.toNat L M → ℕ)
    (ψTile : Tiles d.toNat L M → Vec d L)
    (hψTile_mem : ∀ i, ψTile i ∈ sectorP d L (k i))
    (hψTile_norm : ∀ i, ‖ψTile i‖ = 1)
    {Ψ : Vec d M} (hΨ_proj : Ψ ∈ projectedSpace (V d M))
    (hΨ_fix : ∀ i ∈ I, FixedCountIn (tile (d := d.toNat) (L := L) (M := M) i)
      (L ^ d.toNat - k i) Ψ)
    (hΨ_tile : ∀ i ∈ I, ∀ S' : SetOfSites d M,
      S' ⊆ tile (d := d.toNat) (L := L) (M := M) i →
      ∀ A : Op d M, LocalOn S' A →
        expect (compress (d := d) A) Ψ =
          expect (compress (d := d) A) (liftEmb (embTile i) (ψTile i)))
    (hΨ_rest_hop : ∀ u v : V d M, u ≠ v →
      u ∈ Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M)) →
      v ∈ Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M)) →
      expect (compress (d := d) (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ))) Ψ = 0) :
    expect (tJOp (torusGraph d.toNat M) J) Ψ ≤
      ∑ i ∈ I, (expect (tJOp (torusGraph d.toNat L) J) (ψTile i) +
        (2 + 7 * J) * (2 * (d.toNat : ℝ) * (L : ℝ) ^ (d.toNat - 1))) := by
  have h2 : 2 ≤ L := by have := hl.1; omega
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  have hTtile_eq : ∀ i, Ttile i = (Finset.univ : SetOfSites d L).image (embTile i) :=
    fun i => (image_embTile_eq_tile h2 hbig i).symm
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  let G_M := torusGraph d.toNat M
  let G_L := torusGraph d.toNat L
  have hexp_M : expect (tJOp G_M J) Ψ =
      ∑ u : V d M, ∑ v : V d M,
        if G_M.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0 := by
    unfold expect
    rw [tJOp_eq_sum_rawBondTJ G_M J hΨ_proj, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hcross_le_zero : ∀ u v : V d M, G_M.Adj u v →
      (∀ i ∈ I, ¬(u ∈ Ttile i ∧ v ∈ Ttile i)) →
      expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ ≤ 0 := by
    intro u v hadj hnot_same
    have hsing_nn : 0 ≤ expect (singletOp u v) Ψ :=
      expect_singletOp_nonneg hm hadj hΨ_proj
    have hsplit_bond : expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ =
        expect (compress (d := d) (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ))) Ψ -
          (J / 2) * expect (singletOp u v) Ψ := by
      unfold rawBondTJ expect
      rw [compress_sub, compress_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
      congr 2
      unfold compress
      rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hΨ_proj,
        projectionOp_eq_self (singletOp_mem_projectedSpace u v hΨ_proj)]
    suffices hhop0 :
        expect (compress (d := d) (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ))) Ψ = 0 by
      rw [hsplit_bond, hhop0]
      nlinarith [hj.le, hsing_nn]
    by_cases huI : ∃ i ∈ I, u ∈ Ttile i
    · obtain ⟨i, hi, huT⟩ := huI
      have hvT : v ∉ Ttile i := fun hvT => hnot_same i hi ⟨huT, hvT⟩
      exact expect_hop_cross_eq_zero hΨ_proj (hΨ_fix i hi) (Or.inl ⟨huT, hvT⟩)
    · by_cases hvI : ∃ i ∈ I, v ∈ Ttile i
      · obtain ⟨i, hi, hvT⟩ := hvI
        have huT : u ∉ Ttile i := fun huT => huI ⟨i, hi, huT⟩
        exact expect_hop_cross_eq_zero hΨ_proj (hΨ_fix i hi) (Or.inr ⟨huT, hvT⟩)
      · have huR : u ∈ Rset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun h => by obtain ⟨i, hi, hT⟩ := Finset.mem_biUnion.mp h; exact huI ⟨i, hi, hT⟩⟩
        have hvR : v ∈ Rset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
          fun h => by obtain ⟨i, hi, hT⟩ := Finset.mem_biUnion.mp h; exact hvI ⟨i, hi, hT⟩⟩
        exact hΨ_rest_hop u v hadj.ne huR hvR
  have hdisj_I : (I : Set (Tiles d.toNat L M)).PairwiseDisjoint Ttile :=
    fun i₁ _ i₂ _ h12 => tiles_disjoint d.toNat h2 (Set.mem_univ i₁) (Set.mem_univ i₂) h12
  have hM_le_tiles : expect (tJOp G_M J) Ψ ≤
      ∑ i ∈ I, ∑ u ∈ Ttile i, ∑ v ∈ Ttile i,
        if G_M.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0 := by
    rw [hexp_M]
    have hswap : ∑ i ∈ I, ∑ u ∈ Ttile i, ∑ v ∈ Ttile i,
          (if G_M.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0) =
        ∑ u : V d M, ∑ v : V d M, ∑ i ∈ I,
          if u ∈ Ttile i ∧ v ∈ Ttile i ∧ G_M.Adj u v then
            expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0 := by
      have h1 : ∀ i ∈ I,
          (∑ u ∈ Ttile i, ∑ v ∈ Ttile i,
            if G_M.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0) =
          ∑ u : V d M, ∑ v : V d M,
            if u ∈ Ttile i ∧ v ∈ Ttile i ∧ G_M.Adj u v then
              expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0 := by
        intro i _
        have hsub1 : ∀ u : V d M,
            (∑ v ∈ Ttile i,
              if G_M.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0) =
            ∑ v : V d M,
              if v ∈ Ttile i ∧ G_M.Adj u v then
                expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0 := by
          intro u
          refine (Finset.sum_congr rfl fun v hv => ?_).trans
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_)
          · by_cases h : G_M.Adj u v
            · rw [ite_eq_left h, ite_eq_left ⟨hv, h⟩]
            · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
          · exact ite_eq_right fun h' => hv h'.1
        simp_rw [hsub1]
        refine (Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_)
        · by_cases h : v ∈ Ttile i ∧ G_M.Adj u v
          · rw [ite_eq_left h, ite_eq_left ⟨hu, h⟩]
          · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
        · exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h' => hu h'.1
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hadj : G_M.Adj u v
    · by_cases hsame : ∃ i ∈ I, u ∈ Ttile i ∧ v ∈ Ttile i
      · obtain ⟨i₀, hi₀, hu₀, hv₀⟩ := hsame
        rw [ite_eq_left hadj, Finset.sum_eq_single i₀]
        · simp [hu₀, hv₀, hadj]
        · intro j hj hne
          have hnotu : u ∉ Ttile j :=
            Finset.disjoint_left.mp (hdisj_I hi₀ hj hne.symm) hu₀
          simp [hnotu]
        · intro h; exact absurd hi₀ h
      · rw [ite_eq_left hadj]
        have h0 : ∑ i ∈ I, (if u ∈ Ttile i ∧ v ∈ Ttile i ∧ G_M.Adj u v then
            expect (compress (d := d) (rawBondTJ (d := d) J u v)) Ψ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hsame ⟨i, hi, h.1, h.2.1⟩
        rw [h0]
        exact hcross_le_zero u v hadj fun i hi h => hsame ⟨i, hi, h⟩
    · simp [hadj]
  refine hM_le_tiles.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [hTtile_eq i,
    Finset.sum_image (fun _ _ _ _ h => (embTile i).injective h)]
  have hinner_eq : ∀ u : V d L,
      (∑ v ∈ (Finset.univ : SetOfSites d L).image (embTile i),
        if G_M.Adj (embTile i u) v then
          expect (compress (d := d) (rawBondTJ (d := d) J (embTile i u) v)) Ψ else 0) =
      ∑ v : V d L,
        if G_M.Adj (embTile i u) (embTile i v) then
          expect (compress (d := d) (rawBondTJ (d := d) J u v)) (ψTile i) else 0 := by
    intro u
    rw [Finset.sum_image (fun _ _ _ _ h => (embTile i).injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G_M.Adj (embTile i u) (embTile i v)
    · rw [ite_eq_left hadj, ite_eq_left hadj]
      have hsubT : ({embTile i u, embTile i v} : SetOfSites d M) ⊆ Ttile i := by
        rw [hTtile_eq i]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        · rw [Finset.mem_singleton.mp hzv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
      rw [hΨ_tile i hi _ hsubT _ (LocalOn.rawBondTJ_mem J _ _), expect_rawBondTJ_liftTile]
    · simp [hadj]
  simp_rw [hinner_eq]
  have hexp_L : expect (tJOp G_L J) (ψTile i) =
      ∑ u : V d L, ∑ v : V d L,
        if G_L.Adj u v then
          expect (compress (d := d) (rawBondTJ (d := d) J u v)) (ψTile i) else 0 := by
    unfold expect
    rw [tJOp_eq_sum_rawBondTJ G_L J (hψTile_mem i).1, LinearMap.sum_apply,
      inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hexp_L]
  have hdiff : (∑ u : V d L, ∑ v : V d L,
        if G_M.Adj (embTile i u) (embTile i v) then
          expect (compress (d := d) (rawBondTJ (d := d) J u v)) (ψTile i) else 0) -
      (∑ u : V d L, ∑ v : V d L,
        if G_L.Adj u v then
          expect (compress (d := d) (rawBondTJ (d := d) J u v)) (ψTile i) else 0) ≤
      (2 + 7 * J) * ∑ u : V d L, ∑ v : V d L,
        if G_L.Adj u v ∧ ¬G_M.Adj (embTile i u) (embTile i v) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hadjM : G_M.Adj (embTile i u) (embTile i v)
    · have hadjL : G_L.Adj u v := adj_torusL_of_adj_embTile hbig i hadjM
      rw [ite_eq_left hadjM, ite_eq_left hadjL, sub_self,
        ite_eq_right fun h => h.2 hadjM, mul_zero]
    · by_cases hadjL : G_L.Adj u v
      · simp only [hadjM, hadjL, ite_false, ite_true, not_false_eq_true, and_self,
          zero_sub, mul_one]
        refine (neg_le_abs _).trans ?_
        have hu := unit_cost (compress (d := d) (rawBondTJ (d := d) J u v)) (ψTile i)
        rw [hψTile_norm i, one_pow, mul_one] at hu
        exact hu.trans (onorm_compress_rawBondTJ_le hj.le u v)
      · simp [hadjM, hadjL]
  have hwrap := mul_le_mul_of_nonneg_left (count_wrap_bonds_le hl.1 i) (by positivity : 0 ≤ 2 + 7 * J)
  linarith

private lemma expect_total_packed_le {L M : ℕ} [NeZero L] [NeZero M]
    (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M)
    (hLr : 2 * Z.range < L) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (ψTile : Tiles d.toNat L M → Vec d L)
    (hψTile_norm : ∀ i, ‖ψTile i‖ = 1)
    {Ψ : Vec d M} (hΨ_norm : ‖Ψ‖ = 1)
    (hΨ_tile : ∀ i ∈ I, ∀ S' : SetOfSites d M,
      S' ⊆ tile (d := d.toNat) (L := L) (M := M) i →
      ∀ A : Op d M, LocalOn S' A →
        expect (compress (d := d) A) Ψ =
          expect (compress (d := d) A) (liftEmb (embTile i) (ψTile i))) :
    expect (Z.total M) Ψ ≤
      (∑ i ∈ I, (expect (Z.total L) (ψTile i) +
        2 * (shortFactor d C₀ + ε) * J * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ))) +
      (shortFactor d C₀ + ε) * J *
        ((Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M))).card : ℝ) := by
  have h2 : 2 ≤ L := by have := hl.1; omega
  have hMr : 2 * Z.range < M := by omega
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  have hTtile_eq : ∀ i, Ttile i = (Finset.univ : SetOfSites d L).image (embTile i) :=
    fun i => (image_embTile_eq_tile h2 hbig i).symm
  obtain ⟨hbi_card, hI_le⟩ := card_biUnion_tiles h2 hbig I
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  have hR_card : Rset.card = M ^ d.toNat - I.card * L ^ d.toNat := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
  let K_in := I.biUnion (tileInner (d := d) (L := L) Z.range)
  have hdisj_in : (I : Set (Tiles d.toNat L M)).PairwiseDisjoint
      (tileInner (d := d) (L := L) Z.range) := by
    intro i₁ _ i₂ _ h12
    refine (tiles_disjoint d.toNat h2 (Set.mem_univ i₁) (Set.mem_univ i₂) h12).mono ?_ ?_
    · rw [← image_embTile_eq_tile h2 hbig i₁]; exact Finset.image_subset_image (Finset.subset_univ _)
    · rw [← image_embTile_eq_tile h2 hbig i₂]; exact Finset.image_subset_image (Finset.subset_univ _)
  have hK_in_card : K_in.card = I.card * (innerBox (d := d) (L := L) Z.range).card := by
    calc K_in.card
        = ∑ i ∈ I, (tileInner (d := d) (L := L) Z.range i).card :=
            Finset.card_biUnion hdisj_in
      _ = ∑ _i ∈ I, (innerBox (d := d) (L := L) Z.range).card :=
            Finset.sum_congr rfl fun i _ =>
              Finset.card_image_of_injective _ (embTile i).injective
      _ = I.card * (innerBox (d := d) (L := L) Z.range).card := by
            rw [Finset.sum_const, smul_eq_mul]
  unfold Perturbation.total
  simp_rw [expect_sum_op]
  have hsplitM : ∑ S' : SetOfSites d M, expect (Z.term S') Ψ =
      (∑ S' : SetOfSites d M, if ¬Disjoint S' K_in then expect (Z.term S') Ψ else 0) +
      (∑ S' : SetOfSites d M, if Disjoint S' K_in then expect (Z.term S') Ψ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S' _ => ?_
    by_cases hd : Disjoint S' K_in <;> simp [hd]
  have houtM : (∑ S' : SetOfSites d M, if Disjoint S' K_in then expect (Z.term S') Ψ else 0) ≤
      (shortFactor d C₀ + ε) * J * (K_inᶜ.card : ℝ) := by
    refine (Finset.sum_le_sum fun S' _ => ?_).trans
      (sum_abs_term_disjoint_le hA hMr hm hj hc K_in hΨ_norm)
    split_ifs
    · exact le_abs_self _
    · exact le_rfl
  have hinM : (∑ S' : SetOfSites d M, if ¬Disjoint S' K_in then expect (Z.term S') Ψ else 0) =
      ∑ i ∈ I, ∑ S : SetOfSites d L,
        if ¬Disjoint S (innerBox (d := d) (L := L) Z.range) then
          expect (Z.term S) (ψTile i) else 0 := by
    have hper_S' : ∀ S' : SetOfSites d M,
        (if ¬Disjoint S' K_in then expect (Z.term S') Ψ else 0) =
        ∑ i ∈ I, if ¬Disjoint S' (tileInner (d := d) (L := L) Z.range i) then
          expect (Z.term S') Ψ else 0 := by
      intro S'
      by_cases h0 : Z.term S' = 0
      · simp [h0, expect]
      by_cases hd : Disjoint S' K_in
      · rw [ite_eq_right (not_not.mpr hd)]
        symm
        refine Finset.sum_eq_zero fun i hi => ite_eq_right (not_not.mpr ?_)
        exact hd.mono_right (Finset.subset_biUnion_of_mem _ hi)
      · rw [ite_eq_left hd]
        rw [Finset.disjoint_biUnion_right] at hd
        push Not at hd
        obtain ⟨i₀, hi₀, hnd₀⟩ := hd
        obtain ⟨hsub₀, -⟩ := term_subset_tile_of_not_disjoint_tileInner hA h2 hbig i₀ hnd₀ h0
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left hnd₀]
        · intro j _ hne
          have hdisj_ij : Disjoint (Ttile i₀) (Ttile j) :=
            tiles_disjoint d.toNat h2 (Set.mem_univ i₀) (Set.mem_univ j) hne.symm
          have hd_j : Disjoint S' (tileInner (d := d) (L := L) Z.range j) := by
            refine (hdisj_ij.mono_left hsub₀).mono_right ?_
            rw [hTtile_eq j]
            exact Finset.image_subset_image (Finset.subset_univ _)
          exact ite_eq_right (not_not.mpr hd_j)
        · intro h; exact absurd hi₀ h
    simp_rw [hper_S']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    let DomS := Finset.univ.filter fun S : SetOfSites d L =>
      ¬Disjoint S (innerBox (d := d) (L := L) Z.range)
    have hR_sum : (∑ S : SetOfSites d L,
          if ¬Disjoint S (innerBox (d := d) (L := L) Z.range) then
            expect (Z.term S) (ψTile i) else 0) =
        ∑ S ∈ DomS, expect (Z.term (S.image (embTile i))) Ψ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hndS : ¬Disjoint S (innerBox (d := d) (L := L) Z.range)
      · rw [ite_eq_left hndS, ite_eq_left hndS]
        have hsubT : S.image (embTile i) ⊆ Ttile i := by
          rw [hTtile_eq i]
          exact Finset.image_subset_image (Finset.subset_univ S)
        have heq_term : Z.term (S.image (embTile i)) =
            compress (d := d) (localTerm Z.short (S.image (embTile i)) +
              localTerm Z.tail (S.image (embTile i))) := by
          rw [Perturbation.term, Perturbation.first, Perturbation.rest, compress_add]
        have hloc : LocalOn (S.image (embTile i))
            (localTerm Z.short (S.image (embTile i)) +
              localTerm Z.tail (S.image (embTile i))) :=
          (LocalOn.of_recipe _ Z.short).add (LocalOn.of_recipe _ Z.tail)
        have htile_exp := hΨ_tile i hi (S.image (embTile i)) hsubT _ hloc
        rw [← heq_term] at htile_exp
        rw [htile_exp, expect_term_liftTile hA hLr hbig i hndS (ψTile i)]
      · simp [hndS]
    rw [hR_sum]
    have hinj_img : Set.InjOn (fun S : SetOfSites d L => S.image (embTile i))
        (DomS : Set (SetOfSites d L)) :=
      fun _ _ _ _ h => Finset.image_injective (embTile i).injective h
    have himg_eq : ∑ S' ∈ DomS.image (fun S : SetOfSites d L => S.image (embTile i)),
        expect (Z.term S') Ψ =
        ∑ S ∈ DomS, expect (Z.term (S.image (embTile i))) Ψ :=
      Finset.sum_image hinj_img
    rw [← himg_eq]
    symm
    refine (Finset.sum_congr rfl fun S' hS' => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun S' _ hnotMem => ?_)
    · obtain ⟨S, hSm, rfl⟩ := Finset.mem_image.mp hS'
      obtain ⟨u₀, hu₀S, hu₀in⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hSm).2
      have hnd' : ¬Disjoint (S.image (embTile i))
          (tileInner (d := d) (L := L) Z.range i) :=
        Finset.not_disjoint_iff.mpr
          ⟨embTile i u₀, Finset.mem_image_of_mem _ hu₀S, Finset.mem_image_of_mem _ hu₀in⟩
      exact (ite_eq_left hnd').symm
    · by_cases hnd' : ¬Disjoint S' (tileInner (d := d) (L := L) Z.range i)
      · rw [ite_eq_left hnd']
        by_cases h0 : Z.term S' = 0
        · simp [h0, expect]
        · obtain ⟨-, S, hndS, hS_eq⟩ :=
            term_subset_tile_of_not_disjoint_tileInner hA h2 hbig i hnd' h0
          exfalso
          exact hnotMem (Finset.mem_image.mpr
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hndS⟩, hS_eq⟩)
      · exact ite_eq_right hnd'
  have hL_diff : ∀ i ∈ I,
      (∑ S : SetOfSites d L,
        if ¬Disjoint S (innerBox (d := d) (L := L) Z.range) then
          expect (Z.term S) (ψTile i) else 0) ≤
      (∑ S : SetOfSites d L, expect (Z.term S) (ψTile i)) +
        (shortFactor d C₀ + ε) * J * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ) := by
    intro i _
    have hsplitL : (∑ S : SetOfSites d L,
          if ¬Disjoint S (innerBox (d := d) (L := L) Z.range) then
            expect (Z.term S) (ψTile i) else 0) -
        (∑ S : SetOfSites d L, expect (Z.term S) (ψTile i)) =
        ∑ S : SetOfSites d L,
          if Disjoint S (innerBox (d := d) (L := L) Z.range) then
            -expect (Z.term S) (ψTile i) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hd : Disjoint S (innerBox (d := d) (L := L) Z.range) <;> simp [hd]
    have hbdL : (∑ S : SetOfSites d L,
          if Disjoint S (innerBox (d := d) (L := L) Z.range) then
            -expect (Z.term S) (ψTile i) else 0) ≤
        (shortFactor d C₀ + ε) * J * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ) := by
      refine (Finset.sum_le_sum fun S _ => ?_).trans
        (sum_abs_term_disjoint_le hA hLr hl hj hc _ (hψTile_norm i))
      split_ifs
      · exact neg_le_abs _
      · exact le_rfl
    linarith
  have hK_compl_card : (K_inᶜ.card : ℝ) =
      (Rset.card : ℝ) + (I.card : ℝ) * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ) := by
    have hin_le : (innerBox (d := d) (L := L) Z.range).card ≤ L ^ d.toNat := by
      rw [← card_site d.toNat L]; exact Finset.card_le_univ _
    have h1 : I.card * (innerBox (d := d) (L := L) Z.range).card ≤ I.card * L ^ d.toNat :=
      Nat.mul_le_mul_left I.card hin_le
    have hnat : K_inᶜ.card =
        Rset.card + I.card * ((innerBox (d := d) (L := L) Z.range)ᶜ).card := by
      rw [Finset.card_compl, card_site, hK_in_card,
        Finset.card_compl, card_site, hR_card, Nat.mul_sub]
      omega
    exact_mod_cast hnat
  rw [hsplitM, hinM]
  rw [hK_compl_card] at houtM
  have hsum_L_diff := Finset.sum_le_sum hL_diff
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_L_diff ⊢
  linarith [houtM, hsum_L_diff]

/-- Packing `q₁` copies of an `(L, h₁)`-block and `q₂` copies of an `(L, h₂)`-block inside an
`(M, m)`-torus, filling the remaining `M^d - (q₁ + q₂) L^d` sites with a single spin-up basis
configuration. -/
theorem rawZ_pack_two (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    {L M h₁ h₂ m q₁ q₂ : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M)
    (hLr : 2 * Z.range < L) (hbig : L + 2 ≤ M)
    (hh₁ : h₁ ≤ torusSites d L) (hh₂ : h₂ ≤ torusSites d L) (hM : m ≤ torusSites d M)
    (hqB : q₁ + q₂ ≤ boxCount d.toNat L M)
    (hqh : q₁ * h₁ + q₂ * h₂ ≤ m)
    (hqe : q₁ * (torusSites d L - h₁) + q₂ * (torusSites d L - h₂) ≤ torusSites d M - m) :
    let α₁ : ℝ := (q₁ : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
    let α₂ : ℝ := (q₂ : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
    rawZ Z J M m ≤
      α₁ * rawZ Z J L h₁ + α₂ * rawZ Z J L h₂ +
        zSurfCost d Z J C₀ ε / L + zRestCost d J C₀ ε * (1 - (α₁ + α₂)) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have h2 : 2 ≤ L := by have := hl.1; omega
  let B := boxCount d.toNat L M
  have hcardT : Fintype.card (Tiles d.toNat L M) = B := by simp [Tiles, B, boxCount]
  obtain ⟨A₁, -, hA₁⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Tiles d.toNat L M))) (n := q₁)
    (by rw [Finset.card_univ, hcardT]; omega)
  obtain ⟨A₂, hA₂_sub, hA₂⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ \ A₁ : Finset (Tiles d.toNat L M))) (n := q₂)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcardT, hA₁]; omega)
  have hdisj12 : Disjoint A₁ A₂ :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp (hA₂_sub hi2)).2 hi1
  let I := A₁ ∪ A₂
  have hI_card : I.card = q₁ + q₂ := by
    rw [Finset.card_union_of_disjoint hdisj12, hA₁, hA₂]
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  obtain ⟨hbi_card, hILM⟩ := card_biUnion_tiles h2 hbig I
  rw [hI_card] at hbi_card hILM
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  have hR_card : Rset.card = M ^ d.toNat - (q₁ + q₂) * L ^ d.toNat := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
  change h₁ ≤ L ^ d.toNat at hh₁
  change h₂ ≤ L ^ d.toNat at hh₂
  change m ≤ M ^ d.toNat at hM
  change q₁ * (L ^ d.toNat - h₁) + q₂ * (L ^ d.toNat - h₂) ≤ M ^ d.toNat - m at hqe
  let k : Tiles d.toNat L M → ℕ := fun i => if i ∈ A₁ then h₁ else h₂
  have hsum_elec : ∑ i ∈ I, (L ^ d.toNat - k i) =
      q₁ * (L ^ d.toNat - h₁) + q₂ * (L ^ d.toNat - h₂) := by
    rw [Finset.sum_union hdisj12,
      Finset.sum_congr rfl (fun i hi => by dsimp only [k]; rw [ite_eq_left hi] :
        ∀ i ∈ A₁, L ^ d.toNat - k i = L ^ d.toNat - h₁),
      Finset.sum_congr rfl (fun i hi => by
        dsimp only [k]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj12 hi)] :
        ∀ i ∈ A₂, L ^ d.toNat - k i = L ^ d.toNat - h₂),
      Finset.sum_const, Finset.sum_const, hA₁, hA₂, smul_eq_mul, smul_eq_mul]
  let r_elec : ℕ := (M ^ d.toNat - m) - ∑ i ∈ I, (L ^ d.toNat - k i)
  have hr_tot : (∑ i ∈ I, (L ^ d.toNat - k i)) + r_elec = M ^ d.toNat - m := by
    dsimp only [r_elec]
    rw [hsum_elec]
    exact Nat.add_sub_of_le hqe
  have hr_le_R : r_elec ≤ Rset.card := by
    have hsplit1 : q₁ * (L ^ d.toNat - h₁) + q₁ * h₁ = q₁ * L ^ d.toNat := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hh₁]
    have hsplit2 : q₂ * (L ^ d.toNat - h₂) + q₂ * h₂ = q₂ * L ^ d.toNat := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hh₂]
    have hsplit : (q₁ * (L ^ d.toNat - h₁) + q₂ * (L ^ d.toNat - h₂)) + (q₁ * h₁ + q₂ * h₂) =
        (q₁ + q₂) * L ^ d.toNat := by
      calc _ = (q₁ * (L ^ d.toNat - h₁) + q₁ * h₁) + (q₂ * (L ^ d.toNat - h₂) + q₂ * h₂) := by ring
        _ = _ := by rw [hsplit1, hsplit2, Nat.add_mul]
    rw [hR_card]
    dsimp only [r_elec]
    rw [hsum_elec]
    omega
  obtain ⟨ψ₁, hψ₁_mem, hψ₁_norm, hψ₁_F⟩ :=
    exists_groundVector (Z.ham J L) _ (projected_nonzero d L h₁)
  obtain ⟨ψ₂, hψ₂_mem, hψ₂_norm, hψ₂_F⟩ :=
    exists_groundVector (Z.ham J L) _ (projected_nonzero d L h₂)
  let ψTile : Tiles d.toNat L M → Vec d L := fun i => if i ∈ A₁ then ψ₁ else ψ₂
  have hψTile_mem : ∀ i, ψTile i ∈ sectorP d L (k i) := fun i => by
    dsimp only [ψTile, k]; split_ifs <;> assumption
  have hψTile_norm : ∀ i, ‖ψTile i‖ = 1 := fun i => by
    dsimp only [ψTile]; split_ifs <;> assumption
  have hψTile_F : ∀ i, expect (Z.ham J L) (ψTile i) = Z.F J L (k i) := fun i => by
    dsimp only [ψTile, k]; split_ifs <;> assumption
  obtain ⟨Ψ, hΨ_sec, hΨ_norm, hΨ_fix, hΨ_tile, hΨ_rest_hop⟩ :=
    exists_packed_trial h2 hbig I k ψTile hψTile_mem hψTile_norm hr_tot hr_le_R
  have hvar : Z.F J M m ≤ expect (Z.ham J M) Ψ := variational (Z.ham J M) hΨ_sec hΨ_norm
  let G_M := torusGraph d.toNat M
  let G_L := torusGraph d.toNat L
  have htJ_bound : expect (tJOp G_M J) Ψ ≤
      ∑ i ∈ I, (expect (tJOp G_L J) (ψTile i) +
        (2 + 7 * J) * (2 * (d.toNat : ℝ) * (L : ℝ) ^ (d.toNat - 1))) :=
    expect_tJOp_packed_le hj hl hm hbig I k ψTile hψTile_mem hψTile_norm
      hΨ_sec.1 hΨ_fix hΨ_tile hΨ_rest_hop
  have hZ_bound : expect (Z.total M) Ψ ≤
      (∑ i ∈ I, (expect (Z.total L) (ψTile i) +
        2 * (shortFactor d C₀ + ε) * J * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ))) +
      (shortFactor d C₀ + ε) * J * (Rset.card : ℝ) :=
    expect_total_packed_le hA hj hc hl hm hLr hbig I ψTile hψTile_norm hΨ_norm hΨ_tile
  have he_nn : 0 ≤ ε := eps_nonneg_of_admissible hA hLr hl hj
  have hham_Ψ : expect (Z.ham J M) Ψ = expect (tJOp G_M J) Ψ + expect (Z.total M) Ψ := by
    unfold Perturbation.ham expect
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  have hham_tile : ∀ i ∈ I,
      expect (tJOp G_L J) (ψTile i) + expect (Z.total L) (ψTile i) = Z.F J L (k i) := by
    intro i _
    rw [← hψTile_F i]
    unfold Perturbation.ham expect
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  have hsurf_per_tile :
      (2 + 7 * J) * (2 * (d.toNat : ℝ) * (L : ℝ) ^ (d.toNat - 1)) +
        2 * (shortFactor d C₀ + ε) * J * (((innerBox (d := d) (L := L) Z.range)ᶜ).card : ℝ) ≤
      zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1) := by
    have hsf_nn : 0 ≤ 2 * (shortFactor d C₀ + ε) * J := by
      have : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
      positivity
    have hcompl := mul_le_mul_of_nonneg_left
      (card_innerBox_compl_le (d := d) (L := L) hLr) hsf_nn
    unfold zSurfCost
    linarith
  have hsum_F : ∑ i ∈ I, Z.F J L (k i) = (q₁ : ℝ) * Z.F J L h₁ + (q₂ : ℝ) * Z.F J L h₂ := by
    rw [Finset.sum_union hdisj12,
      Finset.sum_congr rfl (fun i hi => by dsimp only [k]; rw [ite_eq_left hi] :
        ∀ i ∈ A₁, Z.F J L (k i) = Z.F J L h₁),
      Finset.sum_congr rfl (fun i hi => by
        dsimp only [k]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj12 hi)] :
        ∀ i ∈ A₂, Z.F J L (k i) = Z.F J L h₂),
      Finset.sum_const, Finset.sum_const, hA₁, hA₂, nsmul_eq_mul, nsmul_eq_mul]
  have htot_M : Z.F J M m ≤
      (q₁ : ℝ) * Z.F J L h₁ + (q₂ : ℝ) * Z.F J L h₂ +
        (I.card : ℝ) * (zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1)) +
        zRestCost d J C₀ ε * (Rset.card : ℝ) := by
    have h1 : expect (tJOp G_M J) Ψ + expect (Z.total M) Ψ ≤
        (∑ i ∈ I, (Z.F J L (k i) + zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1))) +
          zRestCost d J C₀ ε * (Rset.card : ℝ) := by
      have hcomb := add_le_add htJ_bound hZ_bound
      rw [← add_assoc, ← Finset.sum_add_distrib] at hcomb
      refine hcomb.trans (add_le_add (Finset.sum_le_sum fun i hi => ?_) (le_of_eq rfl))
      have hh_i := hham_tile i hi
      linarith [hsurf_per_tile]
    rw [Finset.sum_add_distrib, hsum_F, Finset.sum_const, nsmul_eq_mul] at h1
    rw [hham_Ψ] at hvar
    linarith
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hLpow : (0 : ℝ) < (L : ℝ) ^ d.toNat := pow_pos hLpos d.toNat
  have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat := pow_pos hMpos d.toNat
  have hd_pos : 1 ≤ d.toNat := by cases d <;> decide
  have hLpow_split : (L : ℝ) ^ (d.toNat - 1) * (L : ℝ) = (L : ℝ) ^ d.toNat := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  dsimp only
  set α₁ : ℝ := (q₁ : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
  set α₂ : ℝ := (q₂ : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
  have hα_le1 : α₁ + α₂ ≤ 1 := by
    dsimp only [α₁, α₂]
    rw [← add_div, ← add_mul, div_le_one hMpow]
    exact_mod_cast hILM
  have hdiv := div_le_div_of_nonneg_right htot_M hMpow.le
  have hrawM : rawZ Z J M m = Z.F J M m / (M : ℝ) ^ d.toNat := by
    rw [rawZ_eq]; unfold torusSites; push_cast; rfl
  have hrawL1 : Z.F J L h₁ = rawZ Z J L h₁ * (L : ℝ) ^ d.toNat := by
    rw [rawZ_eq]; unfold torusSites; push_cast; field_simp [hLpow.ne']
  have hrawL2 : Z.F J L h₂ = rawZ Z J L h₂ * (L : ℝ) ^ d.toNat := by
    rw [rawZ_eq]; unfold torusSites; push_cast; field_simp [hLpow.ne']
  have hR_real : (Rset.card : ℝ) / (M : ℝ) ^ d.toNat = 1 - (α₁ + α₂) := by
    rw [hR_card, Nat.cast_sub hILM]
    push_cast
    dsimp only [α₁, α₂]
    field_simp [hMpow.ne']
  have hsurf_div : ((I.card : ℝ) * (zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1))) /
      (M : ℝ) ^ d.toNat ≤ zSurfCost d Z J C₀ ε / L := by
    have heq_s : ((I.card : ℝ) * (zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1))) /
        (M : ℝ) ^ d.toNat = (α₁ + α₂) * (zSurfCost d Z J C₀ ε / L) := by
      rw [hI_card]
      push_cast
      dsimp only [α₁, α₂]
      rw [← hLpow_split]
      field_simp [hLpos.ne', hMpow.ne']
    have hs_nn : 0 ≤ zSurfCost d Z J C₀ ε / L :=
      div_nonneg (zSurfCost_nonneg d Z hj hc he_nn) hLpos.le
    rw [heq_s]
    exact mul_le_of_le_one_left hs_nn hα_le1
  rw [← hrawM] at hdiv
  have hrew : ((q₁ : ℝ) * Z.F J L h₁ + (q₂ : ℝ) * Z.F J L h₂ +
      (I.card : ℝ) * (zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1)) +
      zRestCost d J C₀ ε * (Rset.card : ℝ)) / (M : ℝ) ^ d.toNat =
      α₁ * rawZ Z J L h₁ + α₂ * rawZ Z J L h₂ +
        ((I.card : ℝ) * (zSurfCost d Z J C₀ ε * (L : ℝ) ^ (d.toNat - 1))) / (M : ℝ) ^ d.toNat +
        zRestCost d J C₀ ε * ((Rset.card : ℝ) / (M : ℝ) ^ d.toNat) := by
    rw [hrawL1, hrawL2]
    dsimp only [α₁, α₂]
    field_simp [hMpow.ne']
  rw [hrew, hR_real] at hdiv
  linarith [hdiv, hsurf_div]

end TwoPopPacking

end FixedU
