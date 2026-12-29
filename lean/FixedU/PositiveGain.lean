-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Statements2D
open Filter Topology WeakExchange CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- The application of the planar large-cell estimate uses a strictly positive
coefficient of the remainder at the fixed exponent 1/10. The size of this
coefficient can be absorbed into the constants in the boundary estimates. -/
def PositiveGain (α : ℝ) : Prop :=
  ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ (p : ℕ) [NeZero p], CellParams L p l →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let s₁ := (q : ℝ) / R;
            let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
            let n_chi := occupation .d2 (thicken .d2 R suppChi) φ;
            β * R ^ 2 * partRemainderXMean2DC p l b_iso χ φ -
              C * δ * (Outside.weightedKinetic .d2 R χ φ + Outside.weightedOccupation χ φ +
                s₁⁻¹ ^ 2 * n_chi) ≤
              D_chiC p l W R χ hχ φ


theorem positiveGain_of_physical {α : ℝ} (hα : α < 1/(Real.pi-1))
    (h : Theorem_3_1_Physical_Complex α) : PositiveGain α := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨1/(Real.pi-1)-α,C,sub_pos.mpr hα,hC,h (1/10) (by norm_num)⟩

end SquareTJ.Statements2D
