-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import HubbardCoexistence.Phys.TheoremTwo
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open HubbardCoexistence HubbardCoexistence.Phys
open scoped BigOperators

section GraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma abs_hopAmp_eq_one {ι : Type*} [DecidableEq ι] (s : SignRule ι) (a b : ι) (S : Finset ι) :
    |hopAmp s a b S| = 1 := by
  have h1 : ∀ k i : ι, |s.sgn k i| = 1 := fun k i => by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, s.sq_one, one_pow]
  unfold hopAmp
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun k _ => by rw [abs_mul, h1, h1, one_mul]

omit [DecidableEq V] in
lemma exists_conf_card {n : ℕ} (hn : n ≤ 2 * Fintype.card V) :
    ∃ S : Conf V, S.card = n := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (V × Fin 2))) (n := n) (by simp; omega)
  exact ⟨S, hS⟩

/-- Placing `n ≤ |V|` spin-up electrons on `n` sites yields a single basis state
with zero diagonal hopping and `|V| - n` defects. -/
theorem eHub_le_half_U_sub (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    {n : ℕ} (hn : n ≤ Fintype.card V) :
    eHub G U n ≤ U / 2 * ((Fintype.card V - n : ℕ) : ℝ) := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (n := n) (by simpa using hn)
  let S0 : Conf V := A ×ˢ ({(0 : Fin 2)} : Finset (Fin 2))
  have hS0_card : S0.card = n := by simp [S0, hA]
  have hmem0 : ∀ x : V, (x, (0 : Fin 2)) ∈ S0 ↔ x ∈ A := fun x => by simp [S0]
  have hmem1 : ∀ x : V, (x, (1 : Fin 2)) ∉ S0 := fun x => by simp [S0]
  have hdef : defects S0 = Fintype.card V - n := by
    have hfilt : (Finset.univ.filter fun x : V => IsDefect S0 x) = Aᶜ := by
      ext x
      simp [IsDefect, hmem0, hmem1]
    unfold defects
    rw [hfilt, Finset.card_compl, hA]
  let ψ : Conf V → ℝ := fun S => if S = S0 then 1 else 0
  have hs : SuppOn (fun S : Conf V => S.card = n) ψ := by
    intro S hS
    have hne : S ≠ S0 := fun h => hS (h ▸ hS0_card)
    simp [ψ, hne]
  have h1 : nsq ψ = 1 := by
    unfold nsq
    rw [Finset.sum_eq_single S0]
    · simp [ψ]
    · intro S _ hne; simp [ψ, hne]
    · simp
  have hdiag : hubMat (stdSign (V × Fin 2)) G U S0 S0 =
      U / 2 * ((Fintype.card V - n : ℕ) : ℝ) := by
    unfold hubMat
    rw [ite_eq_left rfl, hdef, sub_eq_self]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    rintro ⟨-, -, hx, hEq⟩
    have hmem : (x, σ) ∈ hopTo (x, σ) (y, σ) S0 := Finset.mem_insert_self _ _
    rw [← hEq] at hmem
    exact hx hmem
  have hqf : qf (hubMat (stdSign (V × Fin 2)) G U) ψ =
      U / 2 * ((Fintype.card V - n : ℕ) : ℝ) := by
    unfold qf
    rw [Finset.sum_eq_single S0]
    · rw [Finset.sum_eq_single S0]
      · simp [ψ, hdiag]
      · intro T _ hne; simp [ψ, hne]
      · simp
    · intro S _ hne
      refine Finset.sum_eq_zero fun T _ => ?_
      simp [ψ, hne]
    · simp
  unfold eHub
  exact bot_le_of_trial hs (by rw [h1]; exact zero_lt_one) (by rw [hqf, h1, mul_one])

theorem eHub_half_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    eHub G U (Fintype.card V) ≤ 0 := by
  simpa using eHub_le_half_U_sub G U (le_refl (Fintype.card V))

/-- Off-diagonal hopping part of `hubMat`. -/
def hubHopMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S' S : Conf V) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
    if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
    then hopAmp s (x, σ) (y, σ) S else 0

lemma hubHopMat_symm (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S' S : Conf V) : hubHopMat s G S' S = hubHopMat s G S S' := by
  unfold hubHopMat
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun σ _ => hopTerm_reverse s G S' S x y σ

lemma qf_hubMat_split (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℝ) (ψ : Conf V → ℝ) :
    qf (hubMat s G U) ψ =
      (∑ S : Conf V, (U / 2 * (defects S : ℝ)) * ‖ψ S‖ ^ 2) - qf (hubHopMat s G) ψ := by
  have heq : hubMat s G U = fun S' S =>
      (if S' = S then U / 2 * (defects S : ℝ) else 0) - hubHopMat s G S' S := rfl
  rw [heq, qf_sub_mat, qf_diag]

lemma hubHopMat_col_sum (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hG : DegLe G Δ) (S : Conf V) :
    ∑ S' : Conf V, |hubHopMat s G S' S| ≤ (Δ : ℝ) * S.card := by
  have hstep1 : ∑ S' : Conf V, |hubHopMat s G S' S| ≤
      ∑ x : V, ∑ y : V, ∑ σ : Fin 2, ∑ S' : Conf V,
        if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
        then (1 : ℝ) else 0 := by
    calc ∑ S' : Conf V, |hubHopMat s G S' S|
        ≤ ∑ S' : Conf V, ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
            |if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
             then hopAmp s (x, σ) (y, σ) S else 0| := by
          refine Finset.sum_le_sum fun S' _ => ?_
          unfold hubHopMat
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : V, ∑ y : V, ∑ σ : Fin 2, ∑ S' : Conf V,
            if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
            then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun S' _ => ?_
          split_ifs
          · exact abs_hopAmp_eq_one s _ _ _
          · simp
  refine hstep1.trans ?_
  have hinner : ∀ (x y : V) (σ : Fin 2),
      (∑ S' : Conf V,
        if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
        then (1 : ℝ) else 0) ≤
      if (y, σ) ∈ S ∧ G.Adj y x then 1 else 0 := by
    intro x y σ
    by_cases h : G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S
    · have h2 : (y, σ) ∈ S ∧ G.Adj y x := ⟨h.2.1, h.1.symm⟩
      rw [ite_eq_left h2, Finset.sum_eq_single (hopTo (x, σ) (y, σ) S)]
      · simp [h]
      · intro S' _ hne; simp [hne]
      · simp
    · have h0 : ∀ S' : Conf V,
          ¬(G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S) :=
        fun S' h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
      simp only [h0, ite_false, Finset.sum_const_zero]
      split_ifs <;> norm_num
  calc ∑ x : V, ∑ y : V, ∑ σ : Fin 2, ∑ S' : Conf V,
        (if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S then (1 : ℝ) else 0)
      ≤ ∑ x : V, ∑ y : V, ∑ σ : Fin 2, if (y, σ) ∈ S ∧ G.Adj y x then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun σ _ => hinner x y σ
    _ = ∑ y : V, ∑ σ : Fin 2, ∑ x : V, if (y, σ) ∈ S ∧ G.Adj y x then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ y : V, ∑ σ : Fin 2, if (y, σ) ∈ S then (Δ : ℝ) else 0 := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun σ _ => ?_
        by_cases hy : (y, σ) ∈ S
        · simp only [hy, true_and, ite_true, Finset.sum_boole]
          exact_mod_cast hG y
        · simp [hy]
    _ = (Δ : ℝ) * S.card := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem abs_qf_hubHop_le (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hG : DegLe G Δ) (ψ : Conf V → ℝ) :
    |qf (hubHopMat s G) ψ| ≤ ∑ S : Conf V, ((Δ : ℝ) * S.card) * ‖ψ S‖ ^ 2 := by
  refine abs_qf_le_of_row_sum (hubHopMat s G) (fun S => (Δ : ℝ) * S.card) ψ ?_
    (fun S => hubHopMat_col_sum s hG S)
  intro S'
  have hsym : ∑ S : Conf V, |hubHopMat s G S' S| = ∑ S : Conf V, |hubHopMat s G S S'| :=
    Finset.sum_congr rfl fun S _ => by rw [hubHopMat_symm]
  rw [hsym]
  exact hubHopMat_col_sum s hG S'

lemma defects_ge_sub (S : Conf V) : Fintype.card V - S.card ≤ defects S := by
  let occ : Finset V := S.image Prod.fst
  have hocc : occ.card ≤ S.card := Finset.card_image_le
  have hsub : occᶜ ⊆ Finset.univ.filter (fun x : V => IsDefect S x) := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_image, not_exists] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have h0 : (x, (0 : Fin 2)) ∉ S := fun h => hx (x, 0) ⟨h, rfl⟩
    have h1 : (x, (1 : Fin 2)) ∉ S := fun h => hx (x, 1) ⟨h, rfl⟩
    simp [IsDefect, h0, h1]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_compl] at hc
  unfold defects
  omega

/-- Uniform lower bound on `eHub G U n` for `0 ≤ U` and bounded degree `Δ`. -/
theorem eHub_lower_elec {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : n ≤ 2 * Fintype.card V) :
    -((Δ : ℝ) * n) ≤ eHub G U n := by
  obtain ⟨ψ, hψ, h1, he⟩ :=
    exists_minimizer (hubMat (stdSign (V × Fin 2)) G U) (exists_conf_card hn)
  rw [eHub, ← he, qf_hubMat_split]
  have hhop := (abs_le.mp (abs_qf_hubHop_le (stdSign (V × Fin 2)) hG ψ)).2
  have hw : ∑ S : Conf V, ((Δ : ℝ) * S.card) * ‖ψ S‖ ^ 2 = (Δ : ℝ) * n := by
    conv_rhs => rw [← mul_one ((Δ : ℝ) * n), ← h1, nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = n
    · rw [hS]
    · simp [hψ S hS]
  rw [hw] at hhop
  have hdef : 0 ≤ ∑ S : Conf V, (U / 2 * (defects S : ℝ)) * ‖ψ S‖ ^ 2 :=
    Finset.sum_nonneg fun S _ => by positivity
  linarith

/-- Lower bound near the empty-electron (`h → |V|`) endpoint. -/
theorem eHub_lower_few_elec {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : n ≤ Fintype.card V) :
    U / 2 * ((Fintype.card V - n : ℕ) : ℝ) - (Δ : ℝ) * n ≤ eHub G U n := by
  obtain ⟨ψ, hψ, h1, he⟩ :=
    exists_minimizer (hubMat (stdSign (V × Fin 2)) G U) (exists_conf_card (n := n) (by omega))
  rw [eHub, ← he, qf_hubMat_split]
  have hhop := (abs_le.mp (abs_qf_hubHop_le (stdSign (V × Fin 2)) hG ψ)).2
  have hw : ∑ S : Conf V, ((Δ : ℝ) * S.card) * ‖ψ S‖ ^ 2 = (Δ : ℝ) * n := by
    conv_rhs => rw [← mul_one ((Δ : ℝ) * n), ← h1, nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = n
    · rw [hS]
    · simp [hψ S hS]
  rw [hw] at hhop
  have hdef : U / 2 * ((Fintype.card V - n : ℕ) : ℝ) ≤
      ∑ S : Conf V, (U / 2 * (defects S : ℝ)) * ‖ψ S‖ ^ 2 := by
    conv_lhs => rw [← mul_one (U / 2 * _), ← h1, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S.card = n
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hd := defects_ge_sub S
      rw [hS] at hd
      exact_mod_cast hd
    · simp [hψ S hS]
  linarith

/-- Two-sided energy comparison when deleting directed edges from `K` to obtain `G`. -/
theorem abs_eHub_sub_le_delete_bonds (G K : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (hsub : ∀ x y, G.Adj x y → K.Adj x y) (U : ℝ)
    {n : ℕ} (hn : n ≤ 2 * Fintype.card V) :
    |eHub G U n - eHub K U n| ≤
      2 * (∑ x : V, ∑ y : V, if K.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0) := by
  set s := stdSign (V × Fin 2)
  set B : ℝ := ∑ x : V, ∑ y : V, if K.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0
  let diffMat : Conf V → Conf V → ℝ := fun S' S => hubHopMat s K S' S - hubHopMat s G S' S
  have hdiff_eq : ∀ S' S : Conf V, diffMat S' S =
      ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
        if (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
        then hopAmp s (x, σ) (y, σ) S else 0 := by
    intro S' S
    dsimp only [diffMat, hubHopMat]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hG : G.Adj x y
    · simp [hG, hsub x y hG]
    · by_cases hK : K.Adj x y <;> simp [hG, hK]
  have hdiff_symm : ∀ S' S : Conf V, diffMat S' S = diffMat S S' := fun S' S => by
    dsimp only [diffMat]
    rw [hubHopMat_symm s K, hubHopMat_symm s G]
  have hcol : ∀ S : Conf V, ∑ S' : Conf V, |diffMat S' S| ≤ 2 * B := by
    intro S
    have hstep1 : ∑ S' : Conf V, |diffMat S' S| ≤
        ∑ x : V, ∑ y : V, ∑ σ : Fin 2, ∑ S' : Conf V,
          if (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
          then (1 : ℝ) else 0 := by
      calc ∑ S' : Conf V, |diffMat S' S|
          ≤ ∑ S' : Conf V, ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
              |if (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
               then hopAmp s (x, σ) (y, σ) S else 0| := by
            refine Finset.sum_le_sum fun S' _ => ?_
            rw [hdiff_eq]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun S' _ => ?_
            split_ifs
            · exact abs_hopAmp_eq_one s _ _ _
            · simp
    refine hstep1.trans ?_
    have hinner : ∀ (x y : V) (σ : Fin 2),
        (∑ S' : Conf V,
          if (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
          then (1 : ℝ) else 0) ≤
        if K.Adj x y ∧ ¬G.Adj x y then 1 else 0 := by
      intro x y σ
      by_cases h : (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S
      · rw [ite_eq_left h.1, Finset.sum_eq_single (hopTo (x, σ) (y, σ) S)]
        · simp [h]
        · intro S' _ hne; simp [hne]
        · simp
      · have h0 : ∀ S' : Conf V,
            ¬((K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧
              S' = hopTo (x, σ) (y, σ) S) :=
          fun S' h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
        simp only [h0, ite_false, Finset.sum_const_zero]
        split_ifs <;> norm_num
    calc ∑ x : V, ∑ y : V, ∑ σ : Fin 2, ∑ S' : Conf V,
          (if (K.Adj x y ∧ ¬G.Adj x y) ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧
            S' = hopTo (x, σ) (y, σ) S then (1 : ℝ) else 0)
        ≤ ∑ x : V, ∑ y : V, ∑ _σ : Fin 2, if K.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun σ _ => hinner x y σ
      _ = 2 * B := by
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp
  have hqf_diff : ∀ ψ : Conf V → ℝ, |qf (hubMat s G U) ψ - qf (hubMat s K U) ψ| ≤ 2 * B * nsq ψ := by
    intro ψ
    have heq : qf (hubMat s G U) ψ - qf (hubMat s K U) ψ = qf diffMat ψ := by
      rw [qf_hubMat_split, qf_hubMat_split]
      have hsubq : qf diffMat ψ = qf (hubHopMat s K) ψ - qf (hubHopMat s G) ψ :=
        qf_sub_mat (hubHopMat s K) (hubHopMat s G) ψ
      linarith
    rw [heq]
    have hschur := abs_qf_le_of_row_sum diffMat (fun _ => 2 * B) ψ
      (fun S' => by
        have hs : ∑ S : Conf V, |diffMat S' S| = ∑ S : Conf V, |diffMat S S'| :=
          Finset.sum_congr rfl fun S _ => by rw [hdiff_symm]
        rw [hs]; exact hcol S')
      hcol
    simpa only [← Finset.mul_sum, nsq] using hschur
  rw [abs_le]
  constructor
  · obtain ⟨ψG, hsG, h1G, heG⟩ := exists_minimizer (hubMat s G U) (exists_conf_card hn)
    have htr : eHub K U n ≤ qf (hubMat s K U) ψG :=
      bot_le_of_trial hsG (by rw [h1G]; exact zero_lt_one) (by rw [h1G, mul_one])
    have hd := (abs_le.mp (hqf_diff ψG)).1
    rw [h1G, mul_one, heG] at hd
    change -(2 * B) ≤ eHub G U n - qf (hubMat s K U) ψG at hd
    linarith
  · obtain ⟨ψK, hsK, h1K, heK⟩ := exists_minimizer (hubMat s K U) (exists_conf_card hn)
    have htr : eHub G U n ≤ qf (hubMat s G U) ψK :=
      bot_le_of_trial hsK (by rw [h1K]; exact zero_lt_one) (by rw [h1K, mul_one])
    have hd := (abs_le.mp (hqf_diff ψK)).2
    rw [h1K, mul_one, heK] at hd
    change qf (hubMat s G U) ψK - eHub K U n ≤ 2 * B at hd
    linarith

end GraphBounds

end FixedU
