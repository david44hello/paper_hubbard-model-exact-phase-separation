-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NearWindow
public import FixedU.HPacking
public import WeakExchange.PadLimit
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L M q : ℕ} {U η : ℝ}

lemma padded_density {L h : ℕ → ℕ} {x : ℝ} (hq : 0 < q)
    (ht : Tendsto L atTop atTop)
    (hd : Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 x)) :
    Tendsto (fun i => holeDensity d (Pad.nextSide q (L i)) (h i)) atTop (𝓝 x) := by
  have h := hd.div ((Pad.volume_ratio d hq).comp ht) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  have hv : (torusSites d (L i):ℝ) ≠ 0 := by unfold torusSites; positivity
  dsimp only [Pi.div_apply,Function.comp_apply,holeDensity]
  rw [div_div_div_cancel_right₀ hv]

lemma pad_uniform (d : Dim) (hq : 0 < q) (hu : 0 < U) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      rawHub d U L h - rawHub d U (Pad.nextSide q L) h *
        ((torusSites d (Pad.nextSide q L) : ℝ) / torusSites d L) ≤ η := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have seq (n : ℕ) : ∃ L h : ℕ, n ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      η < rawHub d U L h - rawHub d U (Pad.nextSide q L) h *
        ((torusSites d (Pad.nextSide q L) : ℝ) / torusSites d L) := by
    obtain ⟨L,hf,hl⟩ := (hbad.and_eventually (eventually_ge_atTop n)).exists
    push Not at hf
    obtain ⟨ht,h,hh,hx⟩ := hf
    exact ⟨L,h,hl,ht,hh,hx⟩
  choose L h hbig he hh hstrict using seq
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hmem (i : ℕ) : holeDensity d (L i) (h i) ∈ Set.Icc (0:ℝ) 1 := by
    let _ : NeZero (L i) := ⟨even_size_ne_zero (he i)⟩
    have hv := torusSites_pos_real d (L := L i)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hv.le,(div_le_one hv).mpr (by exact_mod_cast hh i)⟩
  obtain ⟨x,hx,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hmem
  have hL := ht.comp hφ.tendsto_atTop
  have hlim := hasLimit_rawHub d hu.le x hx (L ∘ φ) (h ∘ φ) (fun i => ⟨he _,hh _⟩) hL hd
  have hpad := hasLimit_rawHub d hu.le x hx (Pad.nextSide q ∘ L ∘ φ) (h ∘ φ)
    (fun i => ⟨Pad.even_next hq (he _),(hh _).trans
      (Nat.pow_le_pow_left (Pad.side_lt hq _).le _)⟩) ((Pad.next_top hq).comp hL)
    (padded_density (L := L ∘ φ) (h := h ∘ φ) hq hL hd)
  have hv := hlim.sub (hpad.mul ((Pad.volume_ratio d hq).comp hL))
  rw [mul_one,sub_self] at hv
  exact hη.not_ge (ge_of_tendsto hv (Eventually.of_forall fun i => (hstrict (φ i)).le))

lemma raw_from_centered [NeZero L] (d : Dim) (U : ℝ) (h : ℕ) :
    rawH d L U h = rawHub d U L h * torusSites d L - U/2*h := by
  rw [rawH,rawHub_eq,torusE_eq,div_mul_cancel₀ _ (torusSites_pos_real d).ne']

lemma seam_small (d : Dim) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^(d.toNat-1) ≤ η * torusSites d L := by
  have ht := (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds hη),eventually_gt_atTop 0] with L hu hL
  have he := mul_le_mul_of_nonneg_right (div_le_iff₀ (by positivity : (0:ℝ) < L) |>.mp hu.le)
    (by positivity : 0 ≤ (L:ℝ)^(d.toNat-1))
  rw [torusSites,Nat.cast_pow]
  apply he.trans_eq
  rw [mul_assoc,mul_comm (L:ℝ),← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]

end FixedU
