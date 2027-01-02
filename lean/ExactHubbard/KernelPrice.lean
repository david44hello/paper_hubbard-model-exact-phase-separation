-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairMatrix
public import FixedU.JointRead
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open scoped Matrix ComplexConjugate

open WeakExchange.TruncatedPair
variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type} [Fintype ι]

omit [NeZero L] in
lemma scalar_diff (c : ℝ) (A : Kernel d L) (x y : Sites d L) :
    diffGram ((c:ℂ) • A) x y = (c:ℂ) • diffGram A x y := by
  ext i j
  simp only [diffGram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_add,mul_sub]

lemma scalar_bond (p : WeakExchange.Pair d L) (W : Window) (c : ℝ) (A : Kernel d L)
    (x y : Sites d L) :
    gramBondCost p W ((c:ℂ) • A) x y = c * gramBondCost p W A x y := by
  simp only [gramBondCost,scalar_diff,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,← Finset.mul_sum]
  split <;> ring

omit [NeZero L] in
lemma scalar_q (W : Window) (R : ℝ) (A : Kernel d L) (Y : Region d L) (c : ℝ) :
    kernelQ W R ((c:ℂ) • A) Y = c * kernelQ W R A Y := by
  unfold kernelQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← scaleAvg_const_mul]
  refine congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [scalar_diff,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,
    ← Finset.mul_sum,mul_ite,mul_zero]

lemma scalar_qbar (W : Window) (R : ℝ) (p : WeakExchange.Pair d L) (A : Kernel d L)
    (Y : Region d L) (c : ℝ) :
    kernelQbar W R p ((c:ℂ) • A) Y = c * kernelQbar W R p A Y := by
  unfold kernelQbar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← scaleAvg_const_mul]
  refine congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp only [scalar_bond,mul_ite,mul_zero]

omit [NeZero L] in
lemma scalar_trace (A : Kernel d L) (Y : Region d L) (c : ℝ) :
    kernelTrace ((c:ℂ) • A) Y = c * kernelTrace A Y := by
  simp only [kernelTrace,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,Finset.mul_sum]

omit [NeZero L] in
lemma weighted_cost {F : Kernel d L → ℝ}
    (hadd : ∀ A B, F (A+B) = F A + F B)
    (hscale : ∀ A (r : ℝ), F ((r:ℂ) • A) = r * F A)
    {A : Kernel d L} {B : ι → Kernel d L} {t : ℝ} {w : ι → ℝ}
    (h : (t:ℂ) • A = ∑ i, (w i:ℂ) • B i) :
    t * F A = ∑ i, w i * F (B i) := by
  let G : Kernel d L →+ ℝ :=
    ⟨⟨F,by simpa using hscale 0 0⟩,hadd⟩
  rw [← hscale,h]
  change G _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hscale _ _

structure Weighted (p : WeakExchange.Pair d L) (P : ι → WeakExchange.Pair d L)
    (t : ℝ) (w : ι → ℝ) : Prop where
  total : t = ∑ i, w i
  region : ∀ i, p.Ω = (P i).Ω
  spin : ∀ i, p.χ = (P i).χ
  kernel : (t:ℂ) • p.Γ = ∑ i, (w i:ℂ) • (P i).Γ

namespace Weighted
variable {p : WeakExchange.Pair d L} {P : ι → WeakExchange.Pair d L} {t : ℝ} {w : ι → ℝ}
    (h : Weighted p P t w)
include h

lemma trace (Y : Region d L) :
    t * p.localTrace Y = ∑ i, w i * (P i).localTrace Y :=
  weighted_cost (F := fun A => kernelTrace A Y) (fun _ _ => kernelTrace_add _ _ _)
    (fun _ _ => scalar_trace _ _ _) h.kernel

lemma q (W : Window) (R : ℝ) (Y : Region d L) :
    t * p.q W R Y = ∑ i, w i * (P i).q W R Y := by
  simp only [pair_q_eq_kernelQ]
  exact weighted_cost (F := fun A => kernelQ W R A Y) (fun _ _ => kernelQ_add _ _ _ _ _)
    (fun _ _ => scalar_q _ _ _ _ _) h.kernel

lemma qbar (W : Window) (R : ℝ) (Y : Region d L) :
    t * p.qbar W R Y = ∑ i, w i * (P i).qbar W R Y := by
  simp only [pair_qbar_eq_kernelQbar]
  rw [weighted_cost (F := fun A => kernelQbar W R p A Y)
    (fun _ _ => kernelQbar_add _ _ _ _ _ _) (fun _ _ => scalar_qbar _ _ _ _ _ _) h.kernel]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : p.line = (P i).line := by
    funext x
    by_cases hs : x ∈ p.Ω
    · have hs' : x ∈ (P i).Ω := h.region i ▸ hs
      simp only [WeakExchange.Pair.line,WeakExchange.Pair.siteP,hs,hs',ite_true,h.spin i]
    have hs' : x ∉ (P i).Ω := h.region i ▸ hs
    simp only [WeakExchange.Pair.line,WeakExchange.Pair.siteP,hs,hs',ite_false,h.spin i]
  simp only [kernelQbar,gramBondCost,hl]

lemma excess (W : Window) (R μ : ℝ) (Y : Region d L) :
    t * p.excess W R μ Y = ∑ i, w i * (P i).excess W R μ Y := by
  simp only [WeakExchange.Pair.excess,← h.region,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [h.qbar,mul_left_comm t,h.trace,Finset.mul_sum,← Finset.sum_mul,h.total]
  exact congrArg (· + _) (congrArg (_ - ·)
    (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _))

end Weighted

lemma Weighted.truncate {p : WeakExchange.Pair d L} {P : ι → WeakExchange.Pair d L}
    {t : ℝ} {w : ι → ℝ} (h : Weighted p P t w)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    Weighted (p.truncate u hu) (fun i => (P i).truncate u hu) t w := by
  refine ⟨h.total,fun i => congrArg (Finset.filter (fun x => u x ≠ 0)) (h.region i),
    h.spin,?_⟩
  ext a b
  have hh := congrArg (fun A : Kernel d L => A a b) h.kernel
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,WeakExchange.Pair.truncate_kernel]
  rw [show (t:ℂ) * (u a.1 * p.Γ a b * u b.1) =
    u a.1 * ((t:ℂ) * p.Γ a b) * u b.1 by ring,hh,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end ExactHubbard.Coherent
