-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Effective
public import FixedU.Slope
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U C : ℝ} {Z : Perturbation d}

theorem comparison_of_unitary {B : Rotation d L} (hy : B.Preserves) (hr : B.Residual U)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    |rawH d L U h - groundEnergy (B.K U) (sectorH d L h)| ≤ torusSites d L * remainder U := by
  let H := hubbardModelOp (torusGraph d.toNat L) U
  rw [raw_actual U hh,abs_le]
  obtain ⟨χ,hχ,hne⟩ := projected_nonzero d L h
  have ne : ∃ ψ ∈ sectorH d L h, ψ ≠ 0 := ⟨χ,hχ.2,hne⟩
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector H _ ne
  obtain ⟨φ,hφ,h2,hf⟩ := exists_groundVector (B.K U) _ ne
  have hyψ := (hy h hh ψ).mpr hψ
  have hyφ := (hy h hh (B.Y.symm φ)).mp (by simpa)
  have hψ' : ‖B.Y ψ‖ = 1 := by simpa using h1
  have hφ' : ‖B.Y.symm φ‖ = 1 := by simpa using h2
  have h3 := abs_le.mp (B.error_bound U hr h1)
  have h4 := abs_le.mp (B.error_bound U hr hφ')
  rw [B.Y.apply_symm_apply] at h4
  change -(torusSites d L * remainder U) ≤ groundEnergy H _ - _ ∧ groundEnergy H _ - _ ≤ _
  constructor
  · linarith only [hg,h3.1,variational (B.K U) hyψ hψ']
  · linarith only [hf,h4.2,variational H hyφ hφ']

/-- Once the first rotation, the diagonal improvement and the truncation
have been justified, the same perturbation must work at all large volumes.
The local removal estimate is a separate, explicitly identified obligation. -/
def EffectiveLaw (d : Dim) : Prop :=
  ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∃ Z : Perturbation d, Z.Admissible (exchangeJ U) C₀ (C * (Real.log U ^ 4 / U)) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ B : Rotation d L, B.Preserves ∧ B.Residual U ∧
      B.Projected U Z ∧ Commute (D d L) B.W ∧ B.Removal C

theorem Perturbation.increase {C₀ ε ε' J : ℝ} (hj : 0 < J)
    (ha : Z.Admissible J C₀ ε) (hh : ε ≤ ε') : Z.Admissible J C₀ ε' := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro L inst hl ht
  obtain ⟨h1,h2⟩ := ha.2.2 L hl ht
  exact ⟨h1,fun x => (h2 x).trans (mul_le_mul_of_nonneg_right hh hj.le)⟩

/-- Lemma 2.2, including the bound on superpositions and the minimum. -/
theorem sector_conclusions {B : Rotation d L} (hp : 0 < U) (hU : 4*C ≤ U)
    (hy : B.Preserves) (hr : B.Residual U) (he : B.Projected U Z)
    (hw : Commute (D d L) B.W) (hd : B.Removal C) {h : ℕ} (hh : h ≤ torusSites d L) :
    groundEnergy (B.K U) (sectorH d L h) = Z.F (exchangeJ U) L h ∧
    (∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
      Z.F (exchangeJ U) L h + U/2 * expect (D d L) ψ ≤ expect (B.K U) ψ) ∧
    |rawH d L U h - Z.F (exchangeJ U) L h| ≤ torusSites d L * remainder U := by
  have hK := Rotation.ground_K hp hU he hd hw hh
  refine ⟨hK,fun ψ hψ h1 => ?_,by rw [← hK]; exact comparison_of_unitary hy hr hh⟩
  simpa [h1] using Rotation.all_vectors hU he hd hw hh ψ hψ

theorem reduction_of_effective (h : EffectiveLaw d) : ReductionLaw d := by
  obtain ⟨C₀,C,hC₀,hC,h⟩ := h
  refine ⟨C₀,hC₀,?_⟩
  intro ε he
  have hz := zSmall.const_mul C
  rw [mul_zero] at hz
  filter_upwards [h,hz.eventually (gt_mem_nhds he),eventually_ge_atTop (4*C)] with U hu ht hU
  have hp : 0 < U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨Z,hZ,hb⟩ := hu
  refine ⟨Z,Perturbation.increase (div_pos (by norm_num) hp) hZ ht.le, ?_⟩
  filter_upwards [hb] with L hL
  intro inst hl h hh
  obtain ⟨B,hy,hr,he,hw,hd⟩ := hL hl
  exact (sector_conclusions hp hU hy hr he hw hd hh).2.2

/-- In a ground vector the dressed density of double occupations is
at most four times the residual per site divided by U. -/
theorem dressed_doubles {B : Rotation d L} (hp : 0 < U) (hU : 4*C ≤ U)
    (hy : B.Preserves) (hr : B.Residual U) (he : B.Projected U Z)
    (hw : Commute (D d L) B.W) (hd : B.Removal C) {h : ℕ} (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hg : IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ) :
    expect (D d L) (B.Y ψ) ≤ 4 * (torusSites d L * remainder U) / U := by
  obtain ⟨_,hl,hcomp⟩ := sector_conclusions hp hU hy hr he hw hd hh
  have hb := hl (B.Y ψ) ((hy h hh ψ).mpr hg.1) (by rw [B.Y.norm_map, hg.2.1])
  have err := (abs_le.mp (B.error_bound U hr hg.2.1)).1
  rw [hg.2.2, ← raw_actual U hh] at err
  rw [le_div_iff₀ hp]
  linarith only [hb,err,(abs_le.mp hcomp).2]

end FixedU
