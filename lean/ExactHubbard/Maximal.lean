-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Model
public import WeakExchange.Pressure
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- The supporting line is attained between any two points of contact. -/
theorem chord {e : ℝ → ℝ} {D : Set ℝ} {l r m p : ℝ}
    (hc : ConvexOn ℝ D e) (hl : l ∈ D) (hr : r ∈ D) (hlr : l ≤ r)
    (h : ∀ z ∈ D, m*z-p ≤ e z) (ha : e l = m*l-p) (hb : e r = m*r-p) :
    ∀ z ∈ Set.Icc l r, e z = m*z-p := by
  intro z hz
  rw [← segment_eq_Icc hlr] at hz
  obtain ⟨a,b,haa,hbb,hab,rfl⟩ := hz
  apply le_antisymm _ (h _ (hc.1 hl hr haa hbb hab))
  have he := hc.2 hl hr haa hbb hab
  rw [ha, hb] at he
  simp only [smul_eq_mul] at he ⊢
  linarith only [he, congrArg (fun x : ℝ => p*x) hab]

private lemma lines_agree {m p n q x t : ℝ} (h : m*x-p = n*x-q)
    (h' : m*t-p = n*t-q) (hn : t ≠ x) : m = n ∧ p = q := by
  have hs : (m-n)*(t-x) = 0 := by linarith
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hn))
  subst n
  exact ⟨rfl, by linarith⟩

/-- A genuine central affine neighborhood determines a unique supporting
line, whose compact contact set gives the largest interval. -/
theorem largest_exists {e : ℝ → ℝ} {l x r : ℝ}
    (hc : ConvexOn ℝ (Set.Icc 0 1) e) (ht : ContinuousOn e (Set.Icc 0 1))
    (hl : 0 ≤ l) (hlx : l < x) (hxr : x < r) (hr : r ≤ 1)
    (hs : Straight e l r) : ∃ a b, Largest e x a b := by
  obtain ⟨m,p,hm⟩ := hs
  have hx : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hl.trans_lt hlx, hxr.trans_le hr⟩
  have ex := hm x ⟨hlx.le,hxr.le⟩
  obtain ⟨s,h⟩ := support_exists hc hx
  have hleft := h l ⟨hl, (hlx.trans hxr).le.trans hr⟩
  have hright := h r ⟨hl.trans (hlx.trans hxr).le,hr⟩
  have heq : m = s := by
    have s₁ : (m-s)*(x-l) ≤ 0 := by
      linarith only [hleft,ex,hm l ⟨le_rfl,(hlx.trans hxr).le⟩]
    have s₂ : (s-m)*(r-x) ≤ 0 := by
      linarith only [hright,ex,hm r ⟨(hlx.trans hxr).le, le_rfl⟩]
    exact le_antisymm (le_of_not_gt fun hgt =>
      (mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hlx)).not_ge s₁)
      (le_of_not_gt fun hgt => (mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hxr)).not_ge s₂)
  subst s
  have sup : ∀ z ∈ Set.Icc (0:ℝ) 1, m*z-p ≤ e z := by
    intro z hz
    linarith only [h z hz,ex]
  let S := {z ∈ Set.Icc (0:ℝ) 1 | e z = m*z-p}
  have hclosed : IsClosed S :=
    isClosed_Icc.isClosed_eq ht (show ContinuousOn (fun z : ℝ => m*z-p) _ by fun_prop)
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (fun _ hz => hz.1)
  have hxS : x ∈ S := ⟨Set.Ioo_subset_Icc_self hx,ex⟩
  obtain ⟨a,ha⟩ := hcompact.exists_isLeast ⟨x,hxS⟩
  obtain ⟨b,hb⟩ := hcompact.exists_isGreatest ⟨x,hxS⟩
  have hax := ha.2 hxS
  have hxb := hb.2 hxS
  refine ⟨a,b,ha.1.1.1,hax,hxb,hb.1.1.2,⟨m,p,chord hc ha.1.1 hb.1.1
    (hax.trans hxb) sup ha.1.2 hb.1.2⟩,?_⟩
  rintro u v hu hux hxv hv ⟨n,q,hn⟩
  have he := ex.symm.trans (hn x ⟨hux,hxv⟩)
  constructor
  · rcases hux.eq_or_lt with rfl|hux'
    · exact hax
    have ht' : max l u < x := max_lt hlx hux'
    have hs' := (hm _ ⟨le_max_left l u, (ht'.trans hxr).le⟩).symm.trans
      (hn _ ⟨le_max_right l u,ht'.le.trans hxv⟩)
    obtain ⟨rfl,rfl⟩ := lines_agree he hs' ht'.ne
    exact ha.2 ⟨⟨hu,(hux.trans hxv).trans hv⟩,hn u ⟨le_rfl,hux.trans hxv⟩⟩
  · rcases hxv.eq_or_lt with rfl|hxv'
    · exact hxb
    have ht' : x < min r v := lt_min hxr hxv'
    have hs' := (hm _ ⟨(hlx.trans ht').le,min_le_left r v⟩).symm.trans
      (hn _ ⟨hux.trans ht'.le,min_le_right r v⟩)
    obtain ⟨rfl,rfl⟩ := lines_agree he hs' ht'.ne'
    exact hb.2 ⟨⟨hu.trans (hux.trans hxv),hv⟩,hn v ⟨hux.trans hxv,le_rfl⟩⟩

end ExactHubbard
