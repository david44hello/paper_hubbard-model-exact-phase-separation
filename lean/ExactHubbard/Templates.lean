-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Envelope
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {B K : ℝ} {f : ℕ → ℕ → ℝ}

def share (d : Dim) (L M q : ℕ) : ℝ := (q:ℝ) / torusSites d M * torusSites d L

def Templates (d : Dim) (B : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
    ∀ n ≤ 2 * torusSites d L, ∀ m ≤ 2 * torusSites d L,
    ∀ᶠ M : ℕ in atTop, IsEvenTorusSize M →
    ∀ q p : ℕ, q + p = boxCount d.toNat L M →
    q*n+p*m ≤ 2 * torusSites d M ∧
    f M (q*n+p*m) ≤ share d L M q * (f L n + δ) + share d L M p * (f L m + δ) +
      B * (1-(share d L M q + share d L M p)) + δ

def Equicont (d : Dim) (K : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, IsEvenTorusSize M →
    ∀ n ≤ 2 * torusSites d M, ∀ m ≤ 2 * torusSites d M,
    |f M n - f M m| ≤ modCost K (dens d M n) (dens d M m)

lemma density_sum {L : ℕ} (hl : 0 < L) (d : Dim) (M n m q p : ℕ) :
    dens d M (q*n+p*m) = share d L M q * dens d L n + share d L M p * dens d L m := by
  have : NeZero L := ⟨hl.ne'⟩
  have h := torusSites_pos_real (L := L) d
  simp only [share,dens,Nat.cast_add,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ h.ne']
  simp only [div_eq_mul_inv]
  ring

lemma shares {L : ℕ} (hl : 0 < L) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (d : Dim) :
    ∃ q p : ℕ → ℕ, (∀ M, q M + p M = boxCount d.toNat L M) ∧
      Tendsto (fun M => share d L M (q M)) atTop (𝓝 a) ∧
      Tendsto (fun M => share d L M (p M)) atTop (𝓝 b) := by
  have ht : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
  have hd : 0 < d.toNat := by cases d <;> decide
  have hp : (L:ℝ)^d.toNat ≠ 0 := by positivity
  refine ⟨firstCount d.toNat L a,fun M => boxCount d.toNat L M - firstCount d.toNat L a M,
    fun M => Nat.add_sub_of_le (firstCount_le _ _ _ ht),?_,?_⟩
  · simpa only [share,torusSites,Nat.cast_pow,div_mul_cancel₀ _ hp] using
      (ratio_first hd hl ha).mul_const ((L:ℝ)^d.toNat)
  · have h := (ratio_second hd hl ht).mul_const ((L:ℝ)^d.toNat)
    rw [div_mul_cancel₀ _ hp,show 1-a = b by linarith] at h
    simpa only [share,torusSites,Nat.cast_pow] using h

theorem mix_of_templates (hk : 0 ≤ K)
    (hlo : ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → C ≤ f L 0)
    (hu : Equicont d K f) (ht : Templates d B f) : Mix d K f := by
  refine ⟨hk,hlo,?_⟩
  intro δ hd
  let ε := δ/4
  filter_upwards [ht ε (by unfold ε; positivity)] with L h
  intro hl n hn m hm a b ha hb he
  have hp : 0 < L := by have := hl.1; omega
  obtain ⟨q,p,hcnt,hq,hp'⟩ := shares hp ha hb he d
  have he₁ := (hq.mul_const (f L n + ε)).add (hp'.mul_const (f L m + ε))
  have he₂ := (((hq.add hp').const_sub 1).const_mul B)
  have hdens := (hq.mul_const (dens d L n)).add (hp'.mul_const (dens d L m))
  have hlim := ((he₁.add he₂).add_const ε).add (mod_cont K hdens)
  have hlt : a*(f L n+ε)+b*(f L m+ε)+B*(1-(a+b))+ε+0 < a*f L n+b*f L m+δ := by
    unfold ε
    linarith only [hd, congrArg (fun x : ℝ => B*x) he,congrArg (fun x : ℝ => δ*x) he]
  change ∀ᶠ M : ℕ in atTop, _
  filter_upwards [h hl n hn m hm,hu,hlim.eventually (gt_mem_nhds hlt)] with M hM hc hs
  intro hsize k hkn
  obtain ⟨htot,hf⟩ := hM hsize (q M) (p M) (hcnt M)
  have heq := (abs_le.mp (hc hsize k hkn _ htot)).2
  rw [density_sum hp] at heq
  have ht' := mod_triangle hk (dens d M k) (a*dens d L n+b*dens d L m)
    (share d L M (q M) * dens d L n + share d L M (p M) * dens d L m)
  rw [mod_symm K (a*dens d L n+b*dens d L m)] at ht'
  linarith only [ht',heq,hf,hs]

end ExactHubbard.Full
