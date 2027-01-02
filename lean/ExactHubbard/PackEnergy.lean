-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PackLift
public import ExactHubbard.TailControl
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

/- Full-space variant of the two-population estimate in FixedU.ZPackTiles.
Terms meeting an interior lift exactly, so only the complement is charged. -/
variable {d : Dim} {B : ℝ} {P : Recipe d} {L M r : ℕ} [NeZero L] [NeZero M]

def Controlled (P : Recipe d) (L : ℕ) [NeZero L] (B : ℝ) : Prop :=
  let A : Family d L := localTerm P
  A ∅ = 0 ∧ ∀ x, siteMass A x ≤ B

lemma outer_sum (h₀ : localTerm P (∅ : SetOfSites d L) = 0)
    (hB : ∀ x : V d L, siteMass (d := d) (localTerm P) x ≤ B)
    (K : SetOfSites d L) {ψ : Vec d L} (h1 : ‖ψ‖ = 1) :
    (∑ S : SetOfSites d L, if Disjoint S K then |expect (localTerm P S) ψ| else 0) ≤
      B * (Kᶜ.card : ℝ) := by
  apply le_trans _ (touch_sum Kᶜ (fun S => onorm (d := d) (localTerm P S)) B
    (fun _ => norm_nonneg _) (fun x _ => hB x))
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hd : Disjoint S K
  · rw [ite_eq_left hd]
    split
    · rename_i h
      have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        Finset.disjoint_left.mp h hx (Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx))
      simp [he,h₀,expect]
    · have hu := bilin_cost (d := d) (localTerm P S) ψ ψ
      rwa [h1,one_mul,mul_one] at hu
  · rw [ite_eq_right hd]
    split <;> [exact le_rfl; exact norm_nonneg _]

theorem packed_le (hf : BeforeCut.Fits r P) (hL : Controlled P L B) (hM : Controlled P M B)
    (hl : IsEvenTorusSize L) (hLr : 2 * r < L) (hbig : L + 2 ≤ M)
    (I : Finset (Tiles d.toNat L M))
    (ψTile : Tiles d.toNat L M → Vec d L)
    (hψTile_norm : ∀ i, ‖ψTile i‖ = 1)
    {Ψ : Vec d M} (hΨ_norm : ‖Ψ‖ = 1)
    (hΨ_tile : ∀ i ∈ I, ∀ S' : SetOfSites d M,
      S' ⊆ tile (d := d.toNat) (L := L) (M := M) i →
      ∀ A : Op d M, LocalOn S' A →
        expect A Ψ =
          expect A (liftEmb (embTile i) (ψTile i))) :
    expect (finiteOp P M) Ψ ≤
      (∑ i ∈ I, (expect (finiteOp P L) (ψTile i) +
        2 * B * (((innerBox (d := d) (L := L) r)ᶜ).card : ℝ))) +
      B *
        ((Finset.univ \ I.biUnion (tile (d := d.toNat) (L := L) (M := M))).card : ℝ) := by
  have h2 : 2 ≤ L := by have := hl.1; omega
  let Ttile := tile (d := d.toNat) (L := L) (M := M)
  have hTtile_eq : ∀ i, Ttile i = (Finset.univ : SetOfSites d L).image (embTile i) :=
    fun i => (image_embTile_eq_tile h2 hbig i).symm
  obtain ⟨hbi_card, hI_le⟩ := card_biUnion_tiles h2 hbig I
  let Rset : SetOfSites d M := Finset.univ \ I.biUnion Ttile
  have hR_card : Rset.card = M ^ d.toNat - I.card * L ^ d.toNat := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
  let K_in := I.biUnion (tileInner (d := d) (L := L) r)
  have hdisj_in : (I : Set (Tiles d.toNat L M)).PairwiseDisjoint
      (tileInner (d := d) (L := L) r) := by
    intro i₁ _ i₂ _ h12
    refine (tiles_disjoint d.toNat h2 (Set.mem_univ i₁) (Set.mem_univ i₂) h12).mono ?_ ?_
    · rw [← image_embTile_eq_tile h2 hbig i₁]; exact Finset.image_subset_image (Finset.subset_univ _)
    · rw [← image_embTile_eq_tile h2 hbig i₂]; exact Finset.image_subset_image (Finset.subset_univ _)
  have hK_in_card : K_in.card = I.card * (innerBox (d := d) (L := L) r).card := by
    calc K_in.card
        = ∑ i ∈ I, (tileInner (d := d) (L := L) r i).card :=
            Finset.card_biUnion hdisj_in
      _ = ∑ _i ∈ I, (innerBox (d := d) (L := L) r).card :=
            Finset.sum_congr rfl fun i _ =>
              Finset.card_image_of_injective _ (embTile i).injective
      _ = I.card * (innerBox (d := d) (L := L) r).card := by
            rw [Finset.sum_const, smul_eq_mul]
  unfold finiteOp total
  simp_rw [expect_sum_op]
  have hsplitM : ∑ S' : SetOfSites d M, expect (localTerm P S') Ψ =
      (∑ S' : SetOfSites d M, if ¬Disjoint S' K_in then expect (localTerm P S') Ψ else 0) +
      (∑ S' : SetOfSites d M, if Disjoint S' K_in then expect (localTerm P S') Ψ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S' _ => ?_
    by_cases hd : Disjoint S' K_in <;> simp [hd]
  have houtM : (∑ S' : SetOfSites d M, if Disjoint S' K_in then expect (localTerm P S') Ψ else 0) ≤
      B * (K_inᶜ.card : ℝ) := by
    refine (Finset.sum_le_sum fun S' _ => ?_).trans
      (outer_sum hM.1 hM.2 K_in hΨ_norm)
    split_ifs
    · exact le_abs_self _
    · exact le_rfl
  have hinM : (∑ S' : SetOfSites d M, if ¬Disjoint S' K_in then expect (localTerm P S') Ψ else 0) =
      ∑ i ∈ I, ∑ S : SetOfSites d L,
        if ¬Disjoint S (innerBox (d := d) (L := L) r) then
          expect (localTerm P S) (ψTile i) else 0 := by
    have hper_S' : ∀ S' : SetOfSites d M,
        (if ¬Disjoint S' K_in then expect (localTerm P S') Ψ else 0) =
        ∑ i ∈ I, if ¬Disjoint S' (tileInner (d := d) (L := L) r i) then
          expect (localTerm P S') Ψ else 0 := by
      intro S'
      by_cases h0 : localTerm P S' = 0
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
        obtain ⟨hsub₀, -⟩ := inner_subset hf h2 hbig i₀ hnd₀ h0
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left hnd₀]
        · intro j _ hne
          have hdisj_ij : Disjoint (Ttile i₀) (Ttile j) :=
            tiles_disjoint d.toNat h2 (Set.mem_univ i₀) (Set.mem_univ j) hne.symm
          have hd_j : Disjoint S' (tileInner (d := d) (L := L) r j) := by
            refine (hdisj_ij.mono_left hsub₀).mono_right ?_
            rw [hTtile_eq j]
            exact Finset.image_subset_image (Finset.subset_univ _)
          exact ite_eq_right (not_not.mpr hd_j)
        · intro h; exact absurd hi₀ h
    simp_rw [hper_S']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    let DomS := Finset.univ.filter fun S : SetOfSites d L =>
      ¬Disjoint S (innerBox (d := d) (L := L) r)
    have hR_sum : (∑ S : SetOfSites d L,
          if ¬Disjoint S (innerBox (d := d) (L := L) r) then
            expect (localTerm P S) (ψTile i) else 0) =
        ∑ S ∈ DomS, expect (localTerm P (S.image (embTile i))) Ψ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hndS : ¬Disjoint S (innerBox (d := d) (L := L) r)
      · rw [ite_eq_left hndS, ite_eq_left hndS]
        have hsubT : S.image (embTile i) ⊆ Ttile i := by
          rw [hTtile_eq i]
          exact Finset.image_subset_image (Finset.subset_univ S)
        rw [hΨ_tile i hi _ hsubT _ (LocalOn.of_recipe _ P),inner_lift hf hLr hbig i hndS (ψTile i)]
      · simp [hndS]
    rw [hR_sum]
    have hinj_img : Set.InjOn (fun S : SetOfSites d L => S.image (embTile i))
        (DomS : Set (SetOfSites d L)) :=
      fun _ _ _ _ h => Finset.image_injective (embTile i).injective h
    have himg_eq : ∑ S' ∈ DomS.image (fun S : SetOfSites d L => S.image (embTile i)),
        expect (localTerm P S') Ψ =
        ∑ S ∈ DomS, expect (localTerm P (S.image (embTile i))) Ψ :=
      Finset.sum_image hinj_img
    rw [← himg_eq]
    symm
    refine (Finset.sum_congr rfl fun S' hS' => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun S' _ hnotMem => ?_)
    · obtain ⟨S, hSm, rfl⟩ := Finset.mem_image.mp hS'
      obtain ⟨u₀, hu₀S, hu₀in⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hSm).2
      have hnd' : ¬Disjoint (S.image (embTile i))
          (tileInner (d := d) (L := L) r i) :=
        Finset.not_disjoint_iff.mpr
          ⟨embTile i u₀, Finset.mem_image_of_mem _ hu₀S, Finset.mem_image_of_mem _ hu₀in⟩
      exact (ite_eq_left hnd').symm
    · by_cases hnd' : ¬Disjoint S' (tileInner (d := d) (L := L) r i)
      · rw [ite_eq_left hnd']
        by_cases h0 : localTerm P S' = 0
        · simp [h0, expect]
        · obtain ⟨-, S, hndS, hS_eq⟩ :=
            inner_subset hf h2 hbig i hnd' h0
          exfalso
          exact hnotMem (Finset.mem_image.mpr
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hndS⟩, hS_eq⟩)
      · exact ite_eq_right hnd'
  have hL_diff : ∀ i ∈ I,
      (∑ S : SetOfSites d L,
        if ¬Disjoint S (innerBox (d := d) (L := L) r) then
          expect (localTerm P S) (ψTile i) else 0) ≤
      (∑ S : SetOfSites d L, expect (localTerm P S) (ψTile i)) +
        B * (((innerBox (d := d) (L := L) r)ᶜ).card : ℝ) := by
    intro i _
    have hsplitL : (∑ S : SetOfSites d L,
          if ¬Disjoint S (innerBox (d := d) (L := L) r) then
            expect (localTerm P S) (ψTile i) else 0) -
        (∑ S : SetOfSites d L, expect (localTerm P S) (ψTile i)) =
        ∑ S : SetOfSites d L,
          if Disjoint S (innerBox (d := d) (L := L) r) then
            -expect (localTerm P S) (ψTile i) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hd : Disjoint S (innerBox (d := d) (L := L) r) <;> simp [hd]
    have hbdL : (∑ S : SetOfSites d L,
          if Disjoint S (innerBox (d := d) (L := L) r) then
            -expect (localTerm P S) (ψTile i) else 0) ≤
        B * (((innerBox (d := d) (L := L) r)ᶜ).card : ℝ) := by
      refine (Finset.sum_le_sum fun S _ => ?_).trans
        (outer_sum hL.1 hL.2 _ (hψTile_norm i))
      split_ifs
      · exact neg_le_abs _
      · exact le_rfl
    linarith
  have hK_compl_card : (K_inᶜ.card : ℝ) =
      (Rset.card : ℝ) + (I.card : ℝ) * (((innerBox (d := d) (L := L) r)ᶜ).card : ℝ) := by
    have hin_le : (innerBox (d := d) (L := L) r).card ≤ L ^ d.toNat := by
      rw [← card_site d.toNat L]; exact Finset.card_le_univ _
    have h1 : I.card * (innerBox (d := d) (L := L) r).card ≤ I.card * L ^ d.toNat :=
      Nat.mul_le_mul_left I.card hin_le
    have hnat : K_inᶜ.card =
        Rset.card + I.card * ((innerBox (d := d) (L := L) r)ᶜ).card := by
      rw [Finset.card_compl, card_site, hK_in_card,
        Finset.card_compl, card_site, hR_card, Nat.mul_sub]
      omega
    exact_mod_cast hnat
  rw [hsplitM, hinM]
  rw [hK_compl_card] at houtM
  have hsum_L_diff := Finset.sum_le_sum hL_diff
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_L_diff ⊢
  linarith [houtM, hsum_L_diff]

end ExactHubbard.Full
