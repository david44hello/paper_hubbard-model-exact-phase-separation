-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.ZPackTiles
public import FixedU.RecipeCut
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

/- Adapted from FixedU.ZPackTiles. The full-space local recipe commutes
with the tile lift, with no projection on the state. -/
variable {d : Dim} {L M : ℕ} [NeZero L] [NeZero M]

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

/-- If `S'` meets `tileInner r i` and `Z.term S' ≠ 0`, then `S' ⊆ tile i`
and `S' = S.image (embTile i)` for a unique `S` meeting `innerBox r`. -/
theorem inner_subset {r : ℕ} {P : Recipe d} (hf : BeforeCut.Fits r P)
    (h2 : 2 ≤ L) (hm : L + 2 ≤ M)
    (i : Tiles d.toNat L M) {S' : SetOfSites d M}
    (hnd : ¬Disjoint S' (tileInner (d := d) (L := L) r i))
    (hne : localTerm P S' ≠ 0) :
    S' ⊆ tile (d := d.toNat) (L := L) (M := M) i ∧
      ∃ S : SetOfSites d L, ¬Disjoint S (innerBox (d := d) (L := L) r) ∧
        S.image (embTile i) = S' := by
  have hex_sh : ∃ sh ∈ P, ∃ xM : V d M,
      sh.sites.image (place (d := d) (L := M) xM) = S' := by
    by_contra hall
    push Not at hall
    apply hne
    unfold localTerm
    apply List.sum_eq_zero
    intro A hA
    obtain ⟨sh,hsh,rfl⟩ := List.mem_map.mp hA
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (hall sh hsh x)
  obtain ⟨sh, hsh_mem, xM, hxM⟩ := hex_sh
  have hdiam := (hf sh hsh_mem).2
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
`innerBox r`. -/
theorem inner_lift {r : ℕ} {P : Recipe d} (hf : BeforeCut.Fits r P)
    (hLr : 2 * r < L) (hm : L + 2 ≤ M)
    (i : Tiles d.toNat L M) {S : SetOfSites d L}
    (hnd : ¬Disjoint S (innerBox (d := d) (L := L) r)) (ψ : Vec d L) :
    expect (localTerm P (S.image (embTile i))) (liftEmb (embTile i) ψ) =
      expect (localTerm P S) ψ := by
  have hMr : 2 * r < M := by omega
  obtain ⟨u₀, hu₀S, hu₀⟩ := Finset.not_disjoint_iff.mp hnd
  have hsh_sum : ∀ (sh : Shape d), sh ∈ P →
      ∀ χ : Vec d L,
      (∑ xM : V d M, if sh.sites.image (place (d := d) xM) = S.image (embTile i) then
          realize (d := d) xM sh.words else 0) (liftEmb (embTile i) χ) =
      liftEmb (embTile i)
        ((∑ xL : V d L, if sh.sites.image (place (d := d) xL) = S then
            realize (d := d) xL sh.words else 0) χ) := by
    intro sh hsh χ
    have hdiam := (hf sh hsh).2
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
  have hrec : ∀ (Q : Recipe d), (∀ sh ∈ Q, sh ∈ P) →
      ∀ χ : Vec d L,
      localTerm Q (S.image (embTile i)) (liftEmb (embTile i) χ) =
        liftEmb (embTile i) (localTerm Q S χ) := by
    intro P hP χ
    unfold localTerm
    induction P with
    | nil => simp
    | cons sh rest ih =>
      simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add,
        hsh_sum sh (hP sh (by simp)) χ, ih (fun s hs => hP s (by simp [hs]))]
  unfold expect
  rw [hrec P (fun _ h => h),inner_liftEmb]

end ExactHubbard.Full
