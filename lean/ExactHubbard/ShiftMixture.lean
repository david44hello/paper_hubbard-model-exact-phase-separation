-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftRecords
public import ExactHubbard.MeasuredBound
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open FixedU.Spin Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {R U C₀ p μ a₀ ε δ b₁ : ℝ} {Z : Interaction d}
    {f f' F : Ensemble d L} {I B : Region d L}

theorem move_mean (f : Ensemble d L) :
    ∃ F : Ensemble d L, MeanOf f F ∧ ∀ T : Op d L,
      (Outside.unifSiteLaw d L).mean (fun t => (moved f t).avg T) = F.avg T := by
  let N := (torusSites d L : ℝ)
  have hp : 0 < N := torusSites_pos_real d
  let c := (Real.sqrt N)⁻¹
  have hc : c^2 = N⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt hp.le]
  let v (p : V d L × Fin f.n) : Vec d L := (c:ℂ) • (moved f p.1).v p.2
  have hv : ∑ p, ‖v p‖^2 = 1 := by
    rw [Fintype.sum_prod_type]
    have he (t : V d L) : ∑ i : Fin f.n, ‖v (t,i)‖^2 = N⁻¹ := by
      simp only [v,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hc,
        ← Finset.mul_sum]
      exact (congrArg (N⁻¹ * ·) (moved f t).unit).trans (mul_one _)
    simp only [he,Finset.sum_const,sites_card,nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  let Y := Leaf.ensembleOfFamily v hv
  have hT (T : Op d L) : (Outside.unifSiteLaw d L).mean (fun t => (moved f t).avg T) = Y.avg T := by
    rw [show Y = Leaf.ensembleOfFamily v hv from rfl,Leaf.ensembleOfFamily_avg,Fintype.sum_prod_type,
      WeakExchange.Law.mean]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v,real_scale,hc,← Finset.mul_sum,Outside.unifSiteLaw,one_div]
    rfl
  refine ⟨Y,?_,hT⟩
  intro A A' ha
  have he (t : V d L) : (moved f t).avg A = f.avg (A' t) := by
    exact Finset.sum_congr rfl fun i _ =>
      (ha t _ (permute_valid _)).eval (permute_valid _) (f.v i)
  rw [← hT,WeakExchange.Law.mean]
  simp only [he,Outside.unifSiteLaw,← Finset.mul_sum,div_eq_inv_mul,mul_one]

lemma edge_card (B : Region d L) :
    (edgeLayer (d := d) B).card ≤ (2*d.toNat+1)*(boundary d L B).card := by
  have he : edgeLayer (d := d) B ⊆ fringe (d := d) Bᶜ := by
    intro x hx
    obtain ⟨hx,y,hy,h⟩ := Finset.mem_filter.mp hx
    have ha (z) (hz : z ∈ B) (u) (hu : u ∉ B) (had : (torusGraph d.toNat L).Adj z u) :
        (u,z) ∈ boundary d L Bᶜ := by simp [boundary,hz,hu,had.symm]
    rw [fringe,Finset.mem_biUnion]
    rcases h with h|⟨z,hxz,hzy⟩
    · exact ⟨(y,x),ha x hx y hy h,Finset.mem_insert_self _ _⟩
    by_cases hz : z ∈ B
    · exact ⟨(y,z),ha z hz y hy hzy,Finset.mem_insert_of_mem
        (by simpa using hxz.symm : x ∈ (torusGraph d.toNat L).neighborFinset z)⟩
    exact ⟨(z,x),ha x hx z hz hxz,Finset.mem_insert_self _ _⟩
  have h := (Finset.card_le_card he).trans (fringe_size (d := d) Bᶜ)
  rw [boundary_compl] at h
  exact h

lemma border_card (B : Region d L) :
    (border (d := d) B).card ≤ 2 * (boundary d L B).card := by
  have h : (border (d := d) B).card ≤ (boundary d L B).card + (boundary d L Bᶜ).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rwa [boundary_compl,← two_mul] at h

end ExactHubbard.Coherent
