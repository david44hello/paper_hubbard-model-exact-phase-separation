-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CutRates
public import FixedU.ZPackLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P : Series d}

def Fits (r : ℕ) (p : Recipe d) : Prop :=
  ∀ sh ∈ p, sh.sites.card ≤ r ∧
    ∀ a ∈ sh.sites, ∀ b ∈ sh.sites, ∀ j, |a j - b j| ≤ (r:ℤ)

lemma Fits.mono {p : Recipe d} (h : Fits n p) (hle : n ≤ r) : Fits r p := by
  intro sh hsh
  obtain ⟨hc,hd⟩ := h sh hsh
  exact ⟨hc.trans hle,fun a ha b hb j => (hd a ha b hb j).trans (by exact_mod_cast hle)⟩

lemma Fits.append {p t : Recipe d} (h : Fits r p) (h' : Fits r t) : Fits r (p ++ t) := by
  intro sh hs
  exact (List.mem_append.mp hs).elim (h sh) (h' sh)

lemma lattice_adj {x y : Offset d} (h : (ADHH.lattice d.toNat).Adj x y)
    (j : Fin d.toNat) : |x j - y j| ≤ 1 := by
  obtain ⟨_,i,he⟩ := h
  rcases he with he|he <;> rw [he] <;>
    by_cases hji : j = i <;> simp [hji]

lemma Shapes.fits (hP : Shapes P) (n : ℕ) : Fits n (P n) := by
  intro sh hsh
  obtain ⟨hc,hg⟩ := hP n sh hsh
  refine ⟨hc.le,?_⟩
  intro a ha b hb j
  obtain ⟨p,hp⟩ := hg.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  have hl : p.length ≤ n := by rw [← hc]; simpa using hp.length_lt.le
  have he (x y : ↥(sh.sites : Set (Offset d)))
      (hx : ((ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))).Adj x y) :
      |(x.val j:ℝ) - (y.val j:ℝ)| ≤ 1 := by
    exact_mod_cast lattice_adj (d := d) (x := x.val) (y := y.val) hx j
  have ht : |(a j:ℝ) - (b j:ℝ)| ≤ 1 * p.length :=
    walk_change (f := fun z => (z.val j:ℝ)) (t := 1) he p
  rw [one_mul] at ht
  exact_mod_cast ht.trans (Nat.cast_le.mpr hl)

def pack (P : Series d) : ℕ → Recipe d
  | 0 => []
  | n+1 => pack P n ++ P n

lemma pack_fits (hP : Shapes P) (r : ℕ) : Fits r (pack P (r+1)) := by
  induction r with
  | zero => simpa [pack] using hP.fits 0
  | succ r ih =>
    rw [pack]
    exact (ih.mono (Nat.le_succ _)).append (hP.fits _)

lemma place_card {sh : Shape d} (hdiam : ∀ a ∈ sh.sites, ∀ b ∈ sh.sites, ∀ j,
    |a j - b j| ≤ (n:ℤ)) (hn : n < L) (x : V d L) :
    (sh.sites.image (place (d := d) x)).card = sh.sites.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  funext j
  have hj := congrFun heq j
  simp only [place] at hj
  have h0 : ((a j - b j : ℤ) : ZMod L) = 0 := by push_cast; linear_combination hj
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have habs : |a j - b j| < (L:ℤ) := (hdiam a ha b hb j).trans_lt (by exact_mod_cast hn)
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma append_eq (p t : Recipe d) (S : SetOfSites d L) :
    localTerm (p ++ t) S = localTerm p S + localTerm t S := by simp [localTerm]

lemma grade_zero (hP : Shapes P) (hn : n < L) (S : SetOfSites d L) (h : S.card ≠ n) :
    localTerm (P n) S = 0 := by
  unfold localTerm
  apply List.sum_eq_zero
  intro A hA
  obtain ⟨sh,hsh,rfl⟩ := List.mem_map.mp hA
  refine Finset.sum_eq_zero fun x _ => ite_eq_right fun he => h ?_
  rw [← he,place_card (hP.fits n sh hsh).2 hn x,(hP n sh hsh).1]

theorem pack_eq (hP : Shapes P) {A : Family d L} (ha : Agrees P A)
    (hr : r ≤ L) (S : SetOfSites d L) :
    localTerm (pack P r) S = if S.card < r then A S else 0 := by
  induction r with
  | zero => simp [pack,localTerm]
  | succ n ih =>
    rw [pack,append_eq,ih (by omega)]
    by_cases h : S.card = n
    · have he := ha S (by omega)
      rw [h] at he
      rw [ite_eq_right (by omega : ¬ S.card < n),zero_add,← he,ite_eq_left (by omega)]
    · rw [grade_zero hP (by omega) S h,add_zero]
      simp only [show S.card < n+1 ↔ S.card < n by omega]

end BeforeCut

end FixedU
